import Voting.OneSample
import Voting.RankBound
import Voting.MomentBound
import Voting.PoolLottery
import Mathlib.Algebra.BigOperators.Field

/-! The one-ballot guarantee uses the paper's sample rule and raw moment.
The same rule works for every real order at least one. -/

open Finset
noncomputable section
namespace Voting

variable {m n : ℕ}

private def ballotMass (b : Fin m ↪ Fin m) (c : Fin m) : ℝ :=
  (1 / (m : ℝ) + rankWeight b c / harmonicSum m) / 2

private lemma mass_sum (hm : 0 < m) (b : Fin m ↪ Fin m) : ∑ c, ballotMass b c = 1 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hH := (harmonicSum_pos hm).ne'
  simp only [ballotMass, ← sum_div, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, rankWeight_sum]
  field_simp
  ring

/-- Toss a fair coin between a uniform candidate and a harmonic rank
on the observed ballot. The input is a ranking, never a utility vector. -/
def ballotLottery (hm : 0 < m) (b : Fin m ↪ Fin m) : Lottery m 1 where
  mass S := ∑ c, if Pool.single c = S then ballotMass b c else 0
  nonneg S := by
    refine sum_nonneg fun c _ => ?_
    split
    · unfold ballotMass
      have hc := rankWeight_nonneg b c
      have hH := harmonicSum_pos hm
      positivity
    · exact le_rfl
  total := by
    rw [sum_comm]
    simpa using mass_sum hm b

private lemma ballot_moment (hm : 0 < m) (b : Fin m ↪ Fin m) (u : Utility m n) (p : ℝ) :
    moment p u (ballotLottery hm b) =
      ((∑ c, (welfare u (Pool.single c)) ^ p) / (m : ℝ) +
        ∑ c, rankWeight b c / harmonicSum m * (welfare u (Pool.single c)) ^ p) / 2 := by
  simp only [moment, ballotLottery, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true, ballotMass, div_mul_eq_mul_div,
    add_mul, one_mul, ← sum_div, sum_add_distrib]

/-- A moment bound for every benchmark candidate. Averaging is over the
one observed voter and the rule's coin and rank, with welfare on all n voters. -/
theorem oneBallotMoment (hm : 0 < m) (hn : 0 < n) (p : ℝ) (hp : 1 ≤ p)
    {σ : Profile m m n} {u : Utility m n} (hu : Valid σ u) (a : Fin m) :
    (((n : ℝ) / m) ^ p + welfare u (Pool.single a) / ((n : ℝ) * harmonicSum m) *
      welfare u (Pool.single a) ^ p) / 2 ≤
      observed (oneSample (ballotLottery hm)) hn σ u p := by
  let w (c : Fin m) := welfare u (Pool.single c)
  have hw (c : Fin m) : 0 ≤ w c := by
    rw [show w c = ∑ i, u i c from Pool.single_welfare u c]
    exact sum_nonneg fun i _ => hu.nonneg i c
  have hsum : ∑ c, w c = (n : ℝ) := by
    simp only [w, Pool.single_welfare]
    rw [sum_comm]
    simp [hu.unit]
  have hfloor := uniform_moment hm p hp w hw
  rw [hsum] at hfloor
  have hH := harmonicSum_pos hm
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlocal (i : Fin n) :
      (((n : ℝ) / m) ^ p + u i a / harmonicSum m * w a ^ p) / 2 ≤
        moment p u (ballotLottery hm (σ i)) := by
    rw [ballot_moment]
    refine div_le_div_of_nonneg_right (add_le_add hfloor ?_) (by norm_num)
    apply le_trans _ (single_le_sum (f := fun c => rankWeight (σ i) c / harmonicSum m *
      w c ^ p) (fun c _ => mul_nonneg
        (div_nonneg (rankWeight_nonneg _ _) hH.le) (Real.rpow_nonneg (hw c) p)) (mem_univ a))
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (utility_le_rankWeight hu i a) hH.le)
      (Real.rpow_nonneg (hw a) p)
  rw [observed_one]
  apply (le_div_iff₀ hnr).mpr
  refine le_trans ?_ (sum_le_sum (fun i _ => hlocal i))
  rw [← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← sum_mul, ← sum_div, ← Pool.single_welfare]
  unfold w
  exact le_of_eq (by field_simp)

/-- Compare the specified one-ballot rule against every singleton committee. -/
theorem oneBallotGuarantee (hm : 0 < m) (p : ℝ) (hp : 1 ≤ p) (hn : 0 < n)
    {σ : Profile m m n} {u : Utility m n} (hu : Valid σ u) (Y : Committee m 1) :
    welfare u Y ^ p ≤ 2 * ((m : ℝ) * harmonicSum m) ^ (p / (p + 1)) *
      observed (oneSample (ballotLottery hm)) hn σ u p := by
  obtain ⟨a, ha⟩ := card_eq_one.mp Y.property
  rw [show Y = Pool.single a from Subtype.ext ha]
  have hw : 0 ≤ welfare u (Pool.single a) := by
    rw [Pool.single_welfare]
    exact sum_nonneg fun i _ => hu.nonneg i a
  exact harmonic_balance (by exact_mod_cast hm) (by exact_mod_cast hn)
    (harmonicSum_pos hm) hw hp (oneBallotMoment hm hn p hp hu a)

/-- One sampled full ranking suffices for the harmonic upper bound. -/
theorem oneBallotUpper (hm : 0 < m) (p : ℝ) (hp : 1 ≤ p) :
    SampleUpper m 1 m 1 p (2 * ((m : ℝ) * harmonicSum m) ^ (p / (p + 1))) :=
  ⟨oneSample (ballotLottery hm), fun _ hn _ _ hu => oneBallotGuarantee hm p hp hn hu⟩

end Voting
