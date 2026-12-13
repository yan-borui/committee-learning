import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Finite-population estimate after conditioning on the active band.
The weights of the product law may change from one band to the next. -/

open Finset Real
noncomputable section
namespace Voting

variable {A : Type} [Fintype A]

private lemma exp_chord {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    exp z ≤ 1 + (exp 1 - 1) * z := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hz') hz (sub_add_cancel 1 z)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, exp_zero] at h
  linarith

private lemma row_bound (w x : A → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a, w a = 1) (hx : ∀ a, x a ∈ Set.Icc (0 : ℝ) 1)
    {v : ℝ} (hv : 1 ≤ v) :
    ∑ a, w a * exp (x a / v) ≤ exp ((exp 1 - 1) * (∑ a, w a * x a) / v) := by
  have hp : 0 < v := zero_lt_one.trans_le hv
  calc
    _ ≤ ∑ a, (w a + (exp 1 - 1) * (w a * x a) / v) := by
      refine sum_le_sum fun a _ => ?_
      have hz := exp_chord (div_nonneg (hx a).1 hp.le)
        ((div_le_one hp).2 ((hx a).2.trans hv))
      exact (mul_le_mul_of_nonneg_left hz (hw a)).trans_eq (by ring)
    _ = (exp 1 - 1) * (∑ a, w a * x a) / v + 1 := by
      rw [sum_add_distrib, hw1, ← sum_div, ← mul_sum, add_comm]
    _ ≤ _ := add_one_le_exp _

/-- The sample, chosen committee, pools and active band have all been fixed.
There are r unobserved voters out of n. Each has the same finite row law w. -/
theorem conditionalMoment {n r : ℕ} (hr : r ≤ n) (p : ℝ) (hp : 1 ≤ p)
    (w x : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1)
    (hx : ∀ a, x a ∈ Set.Icc (0 : ℝ) 1) :
    ∑ f : Fin r → A, (∏ i, w (f i)) * (∑ i, x (f i)) ^ p ≤
      (p * (1 + (n : ℝ) * ∑ a, w a * x a)) ^ p * exp (exp 1 - 1) := by
  let μ := ∑ a, w a * x a
  let v := 1 + (n : ℝ) * μ
  have hμ : 0 ≤ μ := sum_nonneg fun a _ => mul_nonneg (hw a) (hx a).1
  have hv : 1 ≤ v := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hμ)
  have hv0 := zero_lt_one.trans_le hv
  have hp0 := zero_lt_one.trans_le hp
  have hprod : (∑ a, w a * exp (x a / v)) ^ r ≤ exp (exp 1 - 1) := by
    have h0 : 0 ≤ ∑ a, w a * exp (x a / v) :=
      sum_nonneg fun a _ => mul_nonneg (hw _) (exp_pos _).le
    refine (pow_le_pow_left₀ h0 (row_bound w x hw hw1 hx hv) r).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ hv0]
    have hc : 0 ≤ exp 1 - 1 := by linarith [Real.add_one_le_exp 1]
    have hl : (r : ℝ) * μ ≤ v :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hr : (r : ℝ) ≤ n) hμ).trans
        (le_add_of_nonneg_left zero_le_one)
    change (r : ℝ) * ((exp 1 - 1) * μ) ≤ (exp 1 - 1) * v
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hl hc
  have hpow (z : ℝ) (hz : 0 ≤ z) : z ^ p ≤ (p * v) ^ p * exp (z / v) := by
    have hle : z / (p * v) ≤ exp (z / (p * v)) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have hb := (div_le_iff₀ (mul_pos hp0 hv0)).mp hle
    have h := Real.rpow_le_rpow hz hb hp0.le
    rw [Real.mul_rpow (exp_pos _).le (mul_pos hp0 hv0).le, ← Real.exp_mul,
      show z / (p * v) * p = z / v by field_simp, mul_comm] at h
    exact h
  apply le_trans _ (mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg (mul_pos hp0 hv0).le p))
  rw [Fintype.sum_pow, mul_sum]
  refine sum_le_sum fun f _ => ?_
  rw [prod_mul_distrib, ← Real.exp_sum, ← sum_div]
  have hf := prod_nonneg (s := univ) (fun i _ => hw (f i))
  refine (mul_le_mul_of_nonneg_left (hpow _ (sum_nonneg fun i _ => (hx (f i)).1)) hf).trans_eq ?_
  ring

end Voting
