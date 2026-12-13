import Voting.Defs
import Voting.Hit

/-! A ballot-independent lottery controls both the utility floor and prefix coverage. -/

open Finset
noncomputable section
namespace Voting

variable {m k : ℕ}

/-- Expected utility for one voter under a committee lottery. -/
def payoff (μ : Lottery m k) (v : Fin m → ℝ) : ℝ :=
  ∑ S, μ.mass S * value v S.val

private lemma member_le (v : Fin m → ℝ) {S : Finset (Fin m)} {a : Fin m}
    (ha : a ∈ S) : v a ≤ value v S := by
  rw [value, dite_eq_left (show S.Nonempty from ⟨a, ha⟩)]
  exact le_sup' v ha

private lemma max_nonneg (v : Fin m → ℝ) (hv : ∀ a, 0 ≤ v a)
    (S : Finset (Fin m)) : 0 ≤ value v S := by
  by_cases h : S.Nonempty
  · obtain ⟨a, ha⟩ := h
    exact (hv a).trans (member_le v ha)
  · rw [value, dite_eq_right h]

private lemma coverage (μ : Lottery m k) (v : Fin m → ℝ) (hv : ∀ a, 0 ≤ v a)
    (T : Finset (Fin m)) (z : ℝ) (hz : ∀ a ∈ T, z ≤ v a) :
    (∑ S, μ.mass S * (if ∃ a ∈ T, a ∈ S.val then (1 : ℝ) else 0)) * z ≤ payoff μ v := by
  rw [sum_mul, payoff]
  apply sum_le_sum
  intro S _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg S)
  split
  · next h =>
      obtain ⟨a, ha, hs⟩ := h
      rw [one_mul]
      exact (hz a ha).trans (member_le v hs)
  · rw [zero_mul]
    exact max_nonneg v hv S.val

private def marginal (μ : Lottery m k) (a : Fin m) : ℝ :=
  ∑ S, μ.mass S * (if a ∈ S.val then (1 : ℝ) else 0)

private lemma sum_marginal (μ : Lottery m k) (v : Fin m → ℝ) :
    (∑ a, marginal μ a * v a) ≤ (k : ℝ) * payoff μ v := by
  simp only [marginal, sum_mul]
  rw [sum_comm, payoff, mul_sum]
  apply sum_le_sum
  intro S _
  calc
    _ = μ.mass S * ∑ a ∈ S.val, v a := by
      simp only [mul_assoc, ite_mul, one_mul, zero_mul, ← mul_sum, sum_ite_mem, univ_inter]
    _ ≤ μ.mass S * ∑ _a ∈ S.val, value v S.val :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun _ ha => member_le v ha) (μ.nonneg S)
    _ = _ := by rw [sum_const, S.property, nsmul_eq_mul, mul_left_comm]

private lemma utility_floor (μ : Lottery m k) (hk : 0 < k)
    (hm : ∀ a, (k : ℝ) ≤ (2 * (m : ℝ)) * marginal μ a)
    (v : Fin m → ℝ) (hv : ∀ a, 0 ≤ v a) (hu : (∑ a, v a) = 1) :
    1 ≤ (2 * (m : ℝ)) * payoff μ v := by
  apply le_of_mul_le_mul_left _ (show 0 < (k : ℝ) by exact_mod_cast hk)
  calc
    _ = ∑ a, (k : ℝ) * v a := by rw [← mul_sum, hu]
    _ ≤ ∑ a, 2 * (m : ℝ) * marginal μ a * v a :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hm a) (hv a)
    _ = 2 * (m : ℝ) * ∑ a, marginal μ a * v a := by simp_rw [mul_assoc, ← mul_sum]
    _ ≤ 2 * (m : ℝ) * (k * payoff μ v) :=
      mul_le_mul_of_nonneg_left (sum_marginal μ v) (by positivity)
    _ = _ := mul_left_comm _ _ _

/-- One lottery works simultaneously for every nonnegative unit-sum utility
vector, every candidate, and every subset with a common lower utility bound. -/
theorem base (hk : 0 < k) (hkm : k ≤ m) :
    ∃ μ : Lottery m k, ∀ v : Fin m → ℝ, (∀ a, 0 ≤ v a) → (∑ a, v a) = 1 →
      (1 ≤ (2 * (m : ℝ)) * payoff μ v) ∧
      (∀ a, (k : ℝ) * v a ≤ (2 * (m : ℝ)) * payoff μ v) ∧
      (∀ (T : Finset (Fin m)) (z : ℝ), 0 ≤ z → (∀ a ∈ T, z ≤ v a) →
        (k : ℝ) * T.card * z ≤ ((m : ℝ) + (k : ℝ) * T.card) * payoff μ v) := by
  obtain ⟨p, hp, ht, hh⟩ := hit hk hkm
  let μ : Lottery m k := ⟨p, hp, ht⟩
  have hm (a : Fin m) : (k : ℝ) ≤ (2 * (m : ℝ)) * marginal μ a := by
    have hs : (k : ℝ) ≤ ((m : ℝ) + k) * marginal μ a := by
      simpa [marginal, μ] using hh {a}
    have hn : 0 ≤ marginal μ a :=
      sum_nonneg fun S _ => mul_nonneg (μ.nonneg S) (by split <;> norm_num)
    apply hs.trans
    apply mul_le_mul_of_nonneg_right _ hn
    rw [two_mul]
    exact add_le_add_right (by exact_mod_cast hkm) _
  refine ⟨μ, fun v hv hu => ⟨utility_floor μ hk hm v hv hu, ?_, ?_⟩⟩
  · intro a
    have h : marginal μ a * v a ≤ payoff μ v := by
      simpa [marginal] using coverage μ v hv {a} (v a) (by simp)
    apply (mul_le_mul_of_nonneg_right (hm a) (hv a)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · intro T z hz ht'
    apply (mul_le_mul_of_nonneg_right (hh T) hz).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (coverage μ v hv T z ht') (by positivity)

end Voting
