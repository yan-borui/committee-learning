import Voting.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Give every name in a voter's designated prefix a fixed bonus and spread
the remaining mass uniformly. This works for prefixes of varying size. -/
open Finset
noncomputable section
namespace Voting.Pool
variable {m n t : ℕ}

private def offset (P : Fin n → Finset (Fin m)) (r : ℕ) (i : Fin n) : ℝ :=
  (1 - (P i).card / (2 * (r:ℝ))) / m

def utility (P : Fin n → Finset (Fin m)) (r : ℕ) : Utility m n :=
  fun i x => offset P r i + if x ∈ P i then 1 / (2 * (r:ℝ)) else 0

private lemma offset_nonneg {r : ℕ} (P : Fin n → Finset (Fin m)) (hr : 0 < r)
    (hP : ∀ i, (P i).card ≤ 2 * r) (i : Fin n) : 0 ≤ offset P r i := by
  have hp : 0 < 2 * (r:ℝ) := by positivity
  exact div_nonneg (sub_nonneg.mpr ((div_le_one hp).mpr (by exact_mod_cast hP i)))
    (Nat.cast_nonneg _)

private lemma bonus_sum (P : Fin n → Finset (Fin m)) (r : ℕ) (a : Fin m) :
    (∑ i, utility P r i a) = (∑ i, offset P r i) +
      (univ.filter fun i => a ∈ P i).card / (2 * (r:ℝ)) := by
  unfold utility
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]

theorem witness {M b r : ℕ} (hm : 0 < m) (hr : 0 < r) (hb : 0 < b) (hrb : r*b = M)
    (σ : Profile m t n) (a : Fin m) (P : Fin n → Finset (Fin m))
    (hP : ∀ i, (P i).card ≤ 2 * r)
    (hTop : ∀ i (q : Fin t) c, (∀ j : Fin t, j < q → σ i j ≠ c) →
      c ∈ P i → σ i q ∈ P i)
    (hA : ((univ.filter fun i => a ∈ P i).card:ℝ) * b = n)
    (hC : ∀ c, c ≠ a → ((univ.filter fun i => c ∈ P i).card:ℝ) * m ≤ (n:ℝ)*r) :
    ∃ u : Utility m n, Valid σ u ∧ (n:ℝ) / (2*M) ≤ ∑ i, u i a ∧
      ∀ c, c ≠ a → (∑ i, u i c) ≤ 2 * n / (m:ℝ) := by
  have hr' : 0 < 2 * (r:ℝ) := by positivity
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  refine ⟨utility P r, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i x
    apply add_nonneg (offset_nonneg P hr hP i)
    split <;> positivity
  · intro i
    simp only [utility, sum_add_distrib, ← sum_filter, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, filter_mem_eq_inter, univ_inter, offset]
    field_simp
    ring
  · intro i q x h
    unfold utility
    by_cases hx : x ∈ P i
    · rw [ite_eq_left hx, ite_eq_left (hTop i q x h hx)]
    · rw [ite_eq_right hx]
      apply add_le_add le_rfl
      split <;> positivity
  · rw [bonus_sum]
    have h0 := sum_nonneg (s := univ) (fun i _ => offset_nonneg P hr hP i)
    refine le_add_of_nonneg_of_le h0 ?_
    rw [← hrb, Nat.cast_mul, ← hA, ← mul_assoc, mul_div_mul_right _ _ (by positivity : (b:ℝ) ≠ 0)]
  · intro c hc
    rw [bonus_sum]
    have ho : (∑ i, offset P r i) ≤ (n:ℝ) / m := by
      calc
        _ ≤ ∑ _ : Fin n, 1 / (m:ℝ) := by
          refine sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ hm'.le
          exact sub_le_self _ (by positivity)
        _ = _ := by simp [div_eq_mul_inv]
    have hq : (univ.filter fun i => c ∈ P i).card / (2 * (r:ℝ)) ≤ (n:ℝ) / m := by
      rw [div_le_div_iff₀ hr' hm']
      nlinarith [hC c hc, Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) r]
    rw [mul_div_assoc, two_mul ((n:ℝ)/m)]
    exact add_le_add ho hq

end Voting.Pool
