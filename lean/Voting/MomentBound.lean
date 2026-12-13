import Voting.Defs
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Moment estimates for the two branches of the one-ballot lottery. -/
open Finset
noncomputable section
namespace Voting

/-- Jensen's inequality for a uniform choice among the candidates. -/
theorem uniform_moment {m : ℕ} (hm : 0 < m) (p : ℝ) (hp : 1 ≤ p)
    (w : Fin m → ℝ) (hw : ∀ c, 0 ≤ w c) :
    ((∑ c, w c) / (m : ℝ)) ^ p ≤ (∑ c, (w c) ^ p) / (m : ℝ) := by
  have ht : 0 < ∑ _ : Fin m, (1 : ℝ) := by simpa using hm
  simpa only [centerMass, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, smul_eq_mul, one_mul, Function.comp_apply, div_eq_inv_mul] using
    (convexOn_rpow hp).map_centerMass_le (p := w) (fun _ _ => zero_le_one) ht
      (fun c _ => hw c)

/-- The uniform branch covers small benchmark welfare. For large welfare,
the harmonic branch selects the benchmark often enough on its own. -/
theorem harmonic_balance {m n H W p E : ℝ} (hm : 0 < m) (hn : 0 < n) (hH : 0 < H)
    (hw : 0 ≤ W) (hp : 1 ≤ p) (he : ((n / m) ^ p + W / (n * H) * W ^ p) / 2 ≤ E) :
    W ^ p ≤ 2 * (m * H) ^ (p / (p + 1)) * E := by
  let t := (m * H) ^ (1 / (p + 1))
  let D := (m * H) ^ (p / (p + 1))
  have hmH := mul_pos hm hH
  have ht : 0 < t := Real.rpow_pos_of_pos hmH _
  have hd : 0 < D := Real.rpow_pos_of_pos hmH _
  have hpow : t ^ p = D := by
    unfold t D
    rw [← Real.rpow_mul hmH.le, show 1 / (p + 1) * p = p / (p + 1) by ring]
  have hprod : D * t = m * H := by
    unfold D t
    rw [← Real.rpow_add hmH, ← add_div, div_self (by linarith : p + 1 ≠ 0), Real.rpow_one]
  have hsum := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp he
  have hw' := Real.rpow_nonneg hw p
  calc
    W ^ p ≤ D * ((n / m) ^ p + W / (n * H) * W ^ p) := by
      rcases le_total W (t * (n / m)) with h | h
      · have hsmall := Real.rpow_le_rpow hw h (zero_le_one.trans hp)
        rw [Real.mul_rpow ht.le (div_pos hn hm).le, hpow] at hsmall
        exact hsmall.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
          (mul_nonneg (div_nonneg hw (mul_pos hn hH).le) hw')) hd.le)
      · have hlarge : 1 ≤ D * (W / (n * H)) := by
          rw [← mul_div_assoc, le_div_iff₀ (mul_pos hn hH), one_mul]
          calc
            n * H = D * (t * (n / m)) := by rw [← mul_assoc, hprod]; field_simp
            _ ≤ D * W := mul_le_mul_of_nonneg_left h hd.le
        calc
          W ^ p ≤ D * (W / (n * H)) * W ^ p := le_mul_of_one_le_left hw' hlarge
          _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
              (Real.rpow_nonneg (div_pos hn hm).le p)) hd.le
    _ ≤ D * (E * 2) := mul_le_mul_of_nonneg_left hsum hd.le
    _ = 2 * (m * H) ^ (p / (p + 1)) * E := by unfold D; ring

end Voting
