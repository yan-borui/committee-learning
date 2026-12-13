import Voting.Assignment
import Voting.Budget
import Voting.Conditional
import Voting.Dyadic
import Voting.First
import Voting.Fresh
import Voting.Harmonic
import Voting.PoolRate
import Voting.Replay

namespace Voting

/-- The census lower bound continues to hold for any sample budget. -/
theorem sampledLogLower {m t s : ℕ} (hm : 2^54 ≤ m) (ht : 0 < t) (htm : t ≤ m) :
    SampleLower m 1 t s 2 (((m : ℝ) * Nat.log 2 m) ^ ((2 : ℝ)/3) / 2975) :=
  lower_sample (logLowerAll hm ht htm)

/-- Matching explicit bounds for the second moment, every positive budget,
one winner, and full rankings. Both bounds use the same binary logarithm. -/
theorem fullRankSecond {m s : ℕ} (hm : 2^54 ≤ m) (hs : 0 < s) :
    SampleLower m 1 m s 2 (((m : ℝ) * Nat.log 2 m) ^ ((2 : ℝ)/3) / 2975) ∧
    SampleUpper m 1 m s 2 (4 * ((m : ℝ) * Nat.log 2 m) ^ ((2 : ℝ)/3)) := by
  have hm0 : 0 < m := by omega
  refine ⟨sampledLogLower hm hm0 le_rfl, ?_⟩
  have hH := harmonic_le_dyadic (m := m) (by omega)
  let z := (m : ℝ) * Nat.log 2 m
  have hz : 0 ≤ z := by unfold z; positivity
  have hb : (m : ℝ) * harmonicSum m ≤ 2 * z := by
    unfold z
    rw [mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
  have hc : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (2 : ℝ) / 3 ≤ 1)).trans_eq (Real.rpow_one _)
  have hrate : 2 * ((m : ℝ) * harmonicSum m) ^ ((2 : ℝ) / (2 + 1)) ≤
      4 * z ^ ((2 : ℝ) / 3) := by
    rw [show (2 : ℝ) + 1 = 3 by norm_num]
    have hr := Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) (harmonicSum_pos hm0).le)
      hb (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hz] at hr
    calc
      _ ≤ 2 * (2 * z ^ ((2 : ℝ) / 3)) := mul_le_mul_of_nonneg_left
        (hr.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hz _))) (by norm_num)
      _ = _ := by ring
  obtain ⟨f, hf⟩ := harmonicSampleUpper hm0 hs 2 (by norm_num)
  refine ⟨f, ?_⟩
  intro n hn σ u hu Y
  apply (hf n hn σ u hu Y).trans
  apply mul_le_mul_of_nonneg_right hrate
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro I _
  apply Finset.sum_nonneg
  intro S _
  rw [Real.rpow_two]
  exact mul_nonneg ((f n hn I (fun i => σ i.val)).nonneg S) (sq_nonneg _)

end Voting

/-! Public verification entry point. -/
#check (Voting.first : Voting.First)
#print Voting.First
#print axioms Voting.first
#check Voting.logLower
#print axioms Voting.logLower
#check Voting.logLowerInterval
#print axioms Voting.logLowerInterval
#check Voting.logLowerAll
#print axioms Voting.logLowerAll
#check Voting.assigned_sum
#print axioms Voting.assigned_sum
#check Voting.assigned_moment
#print axioms Voting.assigned_moment
#check Voting.sampleReplay
#print axioms Voting.sampleReplay
#check Voting.freshLoss
#print axioms Voting.freshLoss
#check Voting.conditionalMoment
#print axioms Voting.conditionalMoment
#check Voting.oneBallotMoment
#print axioms Voting.oneBallotMoment
#check Voting.oneBallotUpper
#print axioms Voting.oneBallotUpper
#check Voting.oneFromSample
#print axioms Voting.oneFromSample
#check Voting.harmonicSampleUpper
#print axioms Voting.harmonicSampleUpper
#check Voting.lower_sample
#print axioms Voting.lower_sample
#check Voting.sampledLogLower
#print axioms Voting.sampledLogLower
#check Voting.fullRankSecond
#print axioms Voting.fullRankSecond
