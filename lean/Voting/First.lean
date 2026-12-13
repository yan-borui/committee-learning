import Voting.Base
import Voting.Dominance
import Voting.Ordinal
import Voting.Head
import Voting.Tail
import Mathlib.Tactic.Linarith

/-! First-moment welfare distortion from ordered prefixes.
The candidate-independent lottery covers every reported set. A second
lottery is computed from the ordinal scores alone, before utilities are
chosen. It controls all voters represented inside the prefix. -/

open Finset
noncomputable section
namespace Voting

variable {m k t n : ℕ} {σ : Profile m t n} {u : Utility m n}

private lemma sum_payoff (u : Utility m n) (μ : Lottery m k) :
    ∑ i, payoff μ (u i) = moment 1 u μ := by
  simp only [moment, Real.rpow_one, welfare, payoff, mul_sum]
  rw [sum_comm]

private lemma payoff_nonneg (hu : Valid σ u) (μ : Lottery m k) (i : Fin n) :
    0 ≤ payoff μ (u i) :=
  sum_nonneg fun S _ => mul_nonneg (μ.nonneg S) (val_nonneg hu i S)

private lemma moment_nonneg (hu : Valid σ u) (μ : Lottery m k) :
    0 ≤ moment 1 u μ := by
  rw [← sum_payoff]
  exact sum_nonneg fun i _ => payoff_nonneg hu μ i

private def mix (μ ν : Lottery m k) : Lottery m k where
  mass S := (μ.mass S + ν.mass S) / 2
  nonneg S := div_nonneg (add_nonneg (μ.nonneg S) (ν.nonneg S)) (by norm_num)
  total := by rw [← sum_div, sum_add_distrib, μ.total, ν.total]; norm_num

private lemma mix_eq (u : Utility m n) (μ ν : Lottery m k) :
    moment 1 u (mix μ ν) = (moment 1 u μ + moment 1 u ν) / 2 := by
  simp only [moment, mix, div_mul_eq_mul_div, add_mul, ← sum_div, sum_add_distrib]

/-- For the prefix part the weights may depend on the hidden utility
matrix, since the same lottery works for every weight vector. -/
private lemma prefix_lottery (hn : 0 < n) (hkm : k ≤ m) (σ : Profile m t n)
    (L : ℝ) (hL : 0 < L) :
    ∃ ν : Lottery m k, ∀ (u : Utility m n), Valid σ u → ∀ Y : Committee m k,
      ∃ v : Fin n → ℝ,
        (∀ i, included σ i Y → v i = value (u i) Y.val) ∧
        (∀ i, 0 ≤ v i) ∧
        ∑ i, v i ≤ L * moment 1 u ν + 2 * ((n : ℝ) / L) := by
  classical
  obtain ⟨ν, hν⟩ := dominance hn hkm (rankScore σ) L hL
  refine ⟨ν, ?_⟩
  intro u hu Y
  let v (i : Fin n) := if included σ i Y then value (u i) Y.val else 0
  have hv (i : Fin n) : 0 ≤ v i ∧ v i ≤ 1 := by
    unfold v
    split
    · exact ⟨val_nonneg hu i Y, val_unit hu i Y⟩
    · exact ⟨le_rfl, zero_le_one⟩
  refine ⟨v, fun i hi => ite_eq_left hi, fun i => (hv i).1, (hν Y v hv).trans ?_⟩
  rw [← sum_payoff]
  refine add_le_add_left (mul_le_mul_of_nonneg_left (sum_le_sum ?_) hL.le) _
  intro i _
  rw [mul_sum, payoff]
  apply sum_le_sum
  intro S _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (ν.nonneg S)
  by_cases hi : included σ i Y
  · simp only [v, ite_eq_left hi]
    split
    · next h => rw [mul_one]; exact ordinal hu i Y S hi h
    · rw [mul_zero]; exact val_nonneg hu i S
  · simp only [v, ite_eq_right hi, zero_mul]
    exact val_nonneg hu i S

private lemma scale_bound {d r x z : ℝ} (hd : 0 < d) (hr : 1 ≤ r)
    (hm : (m : ℝ) / d ≤ r) (hx : 0 ≤ x)
    (hz : d * z ≤ ((m : ℝ) + d) * x) : z ≤ 2 * r * x := by
  have h : (m : ℝ) + d ≤ d * (2 * r) := by
    linarith [(div_le_iff₀ hd).mp hm, mul_le_mul_of_nonneg_right hr hd.le]
  apply le_of_mul_le_mul_left _ hd
  rw [← mul_assoc]
  exact hz.trans (mul_le_mul_of_nonneg_right h hx)

private lemma absorb_floor {L R x y z : ℝ} (hL : 0 < L) (hsq : L^2 = (m : ℝ))
    (hR : L ≤ R) (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : (n : ℝ) ≤ 2 * m * x)
    (hz : z ≤ L * y + 2 * ((n : ℝ) / L) + 2 * R * x) :
    z ≤ 16 * R * ((x + y) / 2) := by
  have hf' : (n : ℝ) / L ≤ 2 * L * x := by
    apply (div_le_iff₀ hL).mpr
    exact hf.trans_eq (by rw [← hsq]; ring)
  have hR0 := hL.le.trans hR
  linarith [mul_le_mul_of_nonneg_right hR hx, mul_le_mul_of_nonneg_right hR hy,
    mul_nonneg hR0 hx, mul_nonneg hR0 hy]

/-- Explicit constant for the upper bound, including all committee sizes. -/
theorem firstUpper (hk : 0 < k) (hkm : k ≤ m) (ht : 0 < t) :
    Upper m k t 1 (16 * firstRate m k t) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m from hk.trans_le hkm)
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hL : 0 < Real.sqrt m := Real.sqrt_pos.2 (zero_lt_one.trans_le hm')
  have hR : 1 ≤ firstRate m k t :=
    (le_min ((le_div_iff₀ hk').mpr (by simpa using (show (k : ℝ) ≤ m by exact_mod_cast hkm)))
      (Real.one_le_sqrt.mpr hm')).trans (le_max_left _ _)
  obtain ⟨μ,hμ⟩ := base hk hkm
  by_cases big : (m : ℝ) / k ≤ Real.sqrt m
  · have hr : (m : ℝ) / k ≤ firstRate m k t :=
      (le_min le_rfl big).trans (le_max_left _ _)
    refine ⟨fun _ _ _ => μ, ?_⟩
    intro n hn σ u hu Y
    rw [Real.rpow_one, ← sum_payoff, welfare, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hx := payoff_nonneg hu μ i
    have hR0 := zero_le_one.trans hR
    refine value_le (mul_nonneg (by positivity) hx) ?_
    intro a _
    apply le_of_mul_le_mul_left _ hk'
    apply ((hμ _ (hu.nonneg i) (hu.unit i)).2.1 a).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hx
    linarith [(div_le_iff₀ hk').mp hr, mul_nonneg hk'.le hR0]
  have hr : Real.sqrt m ≤ firstRate m k t :=
    (le_min (le_of_not_ge big) le_rfl).trans (le_max_left _ _)
  have hν (n : ℕ) (hn : 0 < n) (σ : Profile m t n) :=
    prefix_lottery hn hkm σ _ hL
  refine ⟨fun n hn σ => mix μ (hν n hn σ).choose, ?_⟩
  intro n hn σ u hu Y
  obtain ⟨v, hv, hv0, hsum⟩ := (hν n hn σ).choose_spec u hu Y
  have hfloor : (n : ℝ) ≤ 2 * m * moment 1 u μ := by
    rw [← sum_payoff, mul_sum]
    simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
      sum_le_sum (s := univ) (fun i _ => (hμ _ (hu.nonneg i) (hu.unit i)).1)
  rw [Real.rpow_one, mix_eq]
  refine absorb_floor hL (Real.sq_sqrt (Nat.cast_nonneg _)) hr
    (moment_nonneg hu μ) (moment_nonneg hu _) hfloor ?_
  apply le_trans _ (add_le_add_left hsum _)
  rw [welfare, ← sum_payoff, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hx := payoff_nonneg hu μ i
  by_cases hi : included σ i Y
  · rw [hv i hi]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hR)) hx)
  apply le_add_of_nonneg_of_le (hv0 i)
  have hb := (hμ _ (hu.nonneg i) (hu.unit i)).2.2 (univ.image (σ i)) _
    (val_nonneg hu i Y) (unlisted hu i Y hi)
  rw [card_image_of_injective _ (σ i).injective, card_univ, Fintype.card_fin] at hb
  exact scale_bound (mul_pos hk' ht') hR (le_max_right _ _) hx hb

theorem first : First := by
  intro m k t hk hkm ht htm
  refine ⟨firstUpper hk hkm ht, ?_⟩
  unfold firstRate
  rcases le_total (min ((m : ℝ) / k) (Real.sqrt m)) ((m : ℝ) / ((k : ℝ) * t)) with h | h
  · rw [max_eq_right h]
    exact tailLower hk hkm ht htm
  · rw [max_eq_left h]
    exact headLower hk hkm ht htm

end Voting
