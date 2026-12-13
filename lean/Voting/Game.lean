import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Approximate finite minimax by squared positive regret. -/
open Finset
noncomputable section
namespace Voting

private lemma step_sq (x y M : ℝ) (hy : |y| ≤ M) :
    max (x + y) 0 ^ 2 ≤ max x 0 ^ 2 + 2 * (max x 0 * y) + M ^ 2 := by
  have h : max (x + y) 0 ≤ |max x 0 + y| :=
    max_le ((add_le_add (le_max_left x 0) (le_refl y)).trans (le_abs_self _)) (abs_nonneg _)
  have h₁ := (sq_le_sq₀ (le_max_right _ 0) (abs_nonneg _)).2 h
  have h₂ := (sq_le_sq₀ (abs_nonneg y) ((abs_nonneg y).trans hy)).2 hy
  rw [sq_abs] at h₁ h₂
  linarith

variable {A B : Type} [Fintype A] [Fintype B]

/-- Counts of the columns chosen in n responses. A row with positive excess
gets weight equal to its excess. This controls the sum of squared excesses. -/
private lemma response_counts (f : A → B → ℝ) (e M : ℝ)
    (hf : ∀ a b, |f a b - e| ≤ M)
    (h : ∀ w : A → ℝ, (∀ a, 0 ≤ w a) →
      ∃ b, ∑ a, w a * f a b ≤ e * ∑ a, w a) (n : ℕ) :
    ∃ c : B → ℝ, (∀ b, 0 ≤ c b) ∧ (∑ b, c b) = n ∧
      ∑ a, max ((∑ b, c b * f a b) - n * e) 0 ^ 2 ≤
        (n : ℝ) * (Fintype.card A * M ^ 2) := by
  classical
  induction n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, cs, hb⟩ := ih
    let x (a : A) := (∑ b, c b * f a b) - n * e
    let w (a : A) := max (x a) 0
    obtain ⟨j, hj⟩ := h w (fun _ => le_max_right _ _)
    let c' (b : B) := c b + if b = j then 1 else 0
    have hw : ∑ a, w a * (f a j - e) ≤ 0 := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, mul_comm _ e]
      exact sub_nonpos.mpr hj
    refine ⟨c', fun b => add_nonneg (hc b) (by split <;> norm_num), ?_, ?_⟩
    · simp [c', sum_add_distrib, cs]
    · calc
        _ ≤ ∑ a, (w a ^ 2 + 2 * (w a * (f a j - e)) + M ^ 2) := by
          apply sum_le_sum
          intro a _
          have hadd : (∑ b, c' b * f a b) = (∑ b, c b * f a b) + f a j := by
            simp [c', add_mul, sum_add_distrib, ite_mul]
          have hs : (∑ b, c' b * f a b) - (↑(n + 1) : ℝ) * e = x a + (f a j - e) := by
            rw [hadd, Nat.cast_succ]
            unfold x
            ring
          rw [hs]
          exact step_sq (x a) (f a j - e) M (hf a j)
        _ ≤ _ := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
            nsmul_eq_mul, Nat.cast_succ]
          change ∑ a, w a ^ 2 ≤ _ at hb
          linarith

/-- A column lottery that works against every row at once. -/
lemma game [Nonempty A] [Nonempty B] (f : A → B → ℝ) (e : ℝ) (he : 0 < e)
    (h : ∀ w : A → ℝ, (∀ a, 0 ≤ w a) →
      ∃ b, ∑ a, w a * f a b ≤ e * ∑ a, w a) :
    ∃ p : B → ℝ, (∀ b, 0 ≤ p b) ∧ (∑ b, p b) = 1 ∧
      ∀ a, ∑ b, p b * f a b ≤ 2 * e := by
  let R := ∑ a, ∑ b, |f a b - e|
  have hf : ∀ a b, |f a b - e| ≤ R := by
    intro a b
    calc
      _ ≤ ∑ j, |f a j - e| :=
        single_le_sum (f := fun j => |f a j - e|) (fun _ _ => abs_nonneg _) (mem_univ b)
      _ ≤ R := single_le_sum (f := fun i => ∑ j, |f i j - e|)
        (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ a)
  let M := Fintype.card A * R ^ 2
  obtain ⟨n, hn⟩ := exists_nat_gt (M / e ^ 2)
  have he2 := pow_pos he 2
  have hn0 : 0 < (n : ℝ) :=
    lt_of_le_of_lt (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) he2.le) hn
  obtain ⟨c, hc, cs, hb⟩ := response_counts f e R hf h n
  refine ⟨fun b => c b * (n : ℝ)⁻¹, fun b => mul_nonneg (hc b) (inv_nonneg.mpr hn0.le), ?_, ?_⟩
  · rw [← sum_mul, cs, mul_inv_cancel₀ hn0.ne']
  · intro a
    have hi : max ((∑ b, c b * f a b) - n * e) 0 ^ 2 ≤ ((n : ℝ) * e) ^ 2 := by
      calc
        _ ≤ ∑ i, max ((∑ b, c b * f i b) - n * e) 0 ^ 2 :=
          single_le_sum (f := fun i => max ((∑ b, c b * f i b) - n * e) 0 ^ 2)
            (fun i _ => sq_nonneg _) (mem_univ a)
        _ ≤ n * M := hb
        _ ≤ (n : ℝ) * (n * e ^ 2) :=
          mul_le_mul_of_nonneg_left ((div_lt_iff₀ he2).mp hn).le hn0.le
        _ = _ := by ring
    have hrow := (le_max_left _ _).trans
      ((sq_le_sq₀ (le_max_right _ 0) (mul_nonneg hn0.le he.le)).mp hi)
    simp_rw [mul_right_comm (c _) (n : ℝ)⁻¹]
    rw [← sum_mul, mul_inv_le_iff₀ hn0]
    linarith

end Voting
