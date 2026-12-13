import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-! A weighted response to rows indexed by a candidate and a subset of voters. -/

open Finset
noncomputable section
namespace Voting

private lemma voter_bound {A : Type} [Fintype A] (s : A → ℕ)
    (w v : A → ℝ) (hv : ∀ a, 0 ≤ v a) (hle : ∀ a, v a ≤ w a)
    (L : ℝ) (hL : 0 < L) :
    (∑ c, w c * ∑ a, v a * (1 - L * (if s a ≤ s c then (1 : ℝ) else 0))) ≤
      (∑ a, w a) * (∑ a, w a) / L := by
  let f (a c : A) := w c * v a * (if s a ≤ s c then (1 : ℝ) else 0)
  have hf (a c : A) : 0 ≤ f a c := by
    exact mul_nonneg (mul_nonneg ((hv c).trans (hle c)) (hv a)) (by split <;> norm_num)
  -- Among two rows covering this voter, at least one score comparison succeeds.
  have pair (a c : A) : v c * v a ≤ f a c + f c a := by
    rcases le_total (s a) (s c) with hac | hca
    · apply le_add_of_le_of_nonneg _ (hf c a)
      simpa only [f, ite_eq_left hac, mul_one] using mul_le_mul_of_nonneg_right (hle c) (hv a)
    · apply le_add_of_nonneg_of_le (hf a c)
      rw [mul_comm (v c)]
      simpa only [f, ite_eq_left hca, mul_one] using mul_le_mul_of_nonneg_right (hle a) (hv c)
  have hp : (∑ a, v a) ^ 2 ≤ 2 * ∑ c, ∑ a, f a c := by
    calc
      _ = ∑ c, ∑ a, v c * v a := by simp_rw [sq, ← mul_sum, ← sum_mul]
      _ ≤ ∑ c, ∑ a, (f a c + f c a) :=
        sum_le_sum fun c _ => sum_le_sum fun a _ => pair a c
      _ = _ := by
        have swap : (∑ c, ∑ a, f c a) = ∑ c, ∑ a, f a c := sum_comm
        simp_rw [sum_add_distrib]
        rw [swap, two_mul]
  calc
    _ = (∑ c, w c) * (∑ a, v a) - L * ∑ c, ∑ a, f a c := by
      rw [sum_mul, mul_sum _ _ L, ← sum_sub_distrib]
      apply sum_congr rfl
      intro c _
      rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro a _
      unfold f
      ring
    _ ≤ _ := by
      apply (le_div_iff₀ hL).2
      nlinarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg L),
        sq_nonneg ((∑ c, w c) - L * ∑ a, v a), sq_nonneg (∑ c, w c)]

private lemma choose_row {A : Type} [Fintype A] [Nonempty A]
    (w f : A → ℝ) (hw : ∀ a, 0 ≤ w a) (K : ℝ)
    (h : (∑ a, w a * f a) ≤ (∑ a, w a) * K)
    (hzero : (∀ a, w a = 0) → ∀ a, f a ≤ K) :
    ∃ a, f a ≤ K := by
  by_cases hex : ∃ a, 0 < w a
  · obtain ⟨c, hc⟩ := hex
    by_contra! hn
    rw [sum_mul] at h
    exact (not_lt_of_ge h) (sum_lt_sum
      (fun a _ => mul_le_mul_of_nonneg_left (hn a).le (hw a))
      ⟨c, mem_univ _, mul_lt_mul_of_pos_left (hn c) hc⟩)
  · have hz (a : A) : w a = 0 := le_antisymm (le_of_not_gt fun h => hex ⟨a, h⟩) (hw a)
    exact ⟨Classical.arbitrary A, hzero hz _⟩

private lemma sum_voters {n : ℕ} {A : Type} [Fintype A]
    (w : A → ℝ) (F : Fin n → A → ℝ) (L : ℝ)
    (h : ∀ i, (∑ c, w c * F i c) ≤ (∑ a, w a) * (∑ a, w a) / L) :
    (∑ c, w c * ∑ i, F i c) ≤ (∑ a, w a) * (((n : ℝ) / L) * ∑ a, w a) := by
  calc
    _ = ∑ i, ∑ c, w c * F i c := by simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ ∑ _i : Fin n, (∑ a, w a) * (∑ a, w a) / L := sum_le_sum fun i _ => h i
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma mask_sum {n : ℕ} (T : Finset (Fin n)) (x L : ℝ) (g : Fin n → ℝ) :
    (∑ i, (if i ∈ T then x else 0) * (1 - L * g i)) =
      x * ((T.card : ℝ) - L * ∑ i ∈ T, g i) := by
  simp only [ite_mul, zero_mul, sum_ite_mem, univ_inter, ← mul_sum,
    sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]

set_option maxHeartbeats 600000 in
/-- One candidate responds to an arbitrary nonnegative weighting of the rows.
The same candidate is used for all voters. -/
theorem response {n : ℕ} {B : Type} [Fintype B] [Nonempty B]
    (score : Fin n → B → ℕ) (L : ℝ) (hL : 0 < L)
    (w : (B × Finset (Fin n)) → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∃ b : B, ∑ a, w a * ((a.2.card : ℝ) - L * ∑ i ∈ a.2,
       (if score i a.1 ≤ score i b then (1 : ℝ) else 0)) ≤ ((n : ℝ) / L) * ∑ a, w a := by
  let v (i : Fin n) (a : B × Finset (Fin n)) := if i ∈ a.2 then w a else 0
  let F (i : Fin n) (b : B) :=
    ∑ a, v i a * (1 - L * (if score i a.1 ≤ score i b then (1 : ℝ) else 0))
  have total (b : B) : (∑ i, F i b) =
      ∑ a, w a * ((a.2.card : ℝ) - L * ∑ i ∈ a.2,
        (if score i a.1 ≤ score i b then (1 : ℝ) else 0)) := by
    unfold F
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    exact mask_sum a.2 (w a) L (fun i => if score i a.1 ≤ score i b then 1 else 0)
  have avg : (∑ c, w c * ∑ i, F i c.1) ≤
      (∑ a, w a) * (((n : ℝ) / L) * ∑ a, w a) := by
    refine sum_voters (n := n) (A := B × Finset (Fin n)) w (fun i c => F i c.1) L fun i => ?_
    exact voter_bound (A := B × Finset (Fin n)) (fun a => score i a.1) w (v i)
      (fun a => by unfold v; split; exact hw a; exact le_rfl)
      (fun a => by unfold v; split; exact le_rfl; exact hw a) L hL
  obtain ⟨c, hc⟩ := choose_row w (fun c => ∑ i, F i c.1) hw _ avg
    (fun hz a => by rw [total]; simp only [hz, zero_mul, sum_const_zero, mul_zero, le_refl])
  exact ⟨c.1, by rw [← total]; exact hc⟩

end Voting
