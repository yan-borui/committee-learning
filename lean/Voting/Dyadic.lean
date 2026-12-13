import Voting.RankBound
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log

/-! Compare the harmonic normalization with the dyadic scale of the lower bound. -/
open Finset
namespace Voting

private lemma harmonic_blocks (d m : ℕ) (hm : m < 2 ^ d) :
    ∑ i ∈ range m, 1 / ((i : ℝ) + 1) ≤ (d : ℝ) := by
  induction d generalizing m with
  | zero =>
    rw [pow_zero] at hm
    simp [show m = 0 by omega]
  | succ d ih =>
    let q := 2 ^ d
    have hq : 0 < q := by unfold q; positivity
    rw [pow_succ] at hm
    have hsize : m ≤ (q - 1) + q := by unfold q; omega
    calc
      _ ≤ ∑ i ∈ range (q - 1 + q), 1 / ((i : ℝ) + 1) :=
        sum_le_sum_of_subset_of_nonneg (range_mono hsize) (fun _ _ _ => by positivity)
      _ ≤ (d : ℝ) + 1 := by
        rw [sum_range_add]
        refine add_le_add (ih (q - 1) (show q - 1 < q by omega)) ?_
        -- The last block contains q terms, each at most 1/q.
        calc
          _ ≤ ∑ _j ∈ range q, 1 / (q : ℝ) := by
            apply sum_le_sum
            intro j _
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast (show q ≤ q - 1 + j + 1 by omega)
          _ = 1 := by
            rw [sum_const, card_range, nsmul_eq_mul, mul_one_div, div_self (by positivity)]
      _ = _ := (Nat.cast_succ d).symm

theorem harmonic_le_dyadic {m : ℕ} (hm : 2 ≤ m) :
    harmonicSum m ≤ 2 * (Nat.log 2 m : ℝ) := by
  have hp : 1 ≤ Nat.log 2 m := Nat.log_pos (by decide) hm
  calc
    _ = ∑ i ∈ range m, 1 / ((i : ℝ) + 1) :=
      Fin.sum_univ_eq_sum_range (fun i => 1 / ((i : ℝ) + 1)) m
    _ ≤ ((Nat.log 2 m).succ : ℝ) :=
      harmonic_blocks _ _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m)
    _ ≤ _ := by
      rw [Nat.cast_succ, two_mul]
      exact add_le_add le_rfl (by exact_mod_cast hp)

end Voting
