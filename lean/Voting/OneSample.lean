import Voting.Defs
import Mathlib.Algebra.BigOperators.Field

/-! Uniform samples of one voter and simulation of sampling from a census. -/
open Finset
noncomputable section
namespace Voting

variable {m k t n s : ℕ}

private def onlyVoter (hn : 0 < n) (I : Committee n (min 1 n)) : ↥I.val :=
  let h : I.val.Nonempty := card_pos.mp (by rw [I.property, min_eq_left hn]; exact Nat.zero_lt_one)
  ⟨h.choose, h.choose_spec⟩

private def voterEquiv (hn : 0 < n) : Committee n (min 1 n) ≃ Fin n where
  toFun I := (onlyVoter hn I).val
  invFun i := ⟨{i}, by rw [card_singleton, min_eq_left hn]⟩
  left_inv I := by
    refine Subtype.ext (eq_of_subset_of_card_le (singleton_subset_iff.mpr
      (onlyVoter hn I).property) ?_)
    rw [I.property, card_singleton, min_eq_left hn]
  right_inv i := mem_singleton.mp (onlyVoter hn ⟨{i}, by rw [card_singleton, min_eq_left hn]⟩).property

/-- Apply a ballot lottery using only the unique report in a one-voter sample. -/
def oneSample (g : (Fin t ↪ Fin m) → Lottery m k) : SampleRule m k t 1 :=
  fun _ hn I reports => g (reports (onlyVoter hn I))

theorem observed_one (g : (Fin t ↪ Fin m) → Lottery m k) (hn : 0 < n)
    (σ : Profile m t n) (u : Utility m n) (p : ℝ) :
    observed (oneSample g) hn σ u p = (∑ i : Fin n, moment p u (g (σ i))) / (n : ℝ) := by
  unfold observed
  rw [Fintype.card_congr (voterEquiv hn), Fintype.card_fin]
  exact congrArg (fun a : ℝ => a / n)
    ((voterEquiv hn).sum_comp (fun i => moment p u (g (σ i))))

/-- Average over all subsets of the prescribed size, retaining their voter identities. -/
private def simulateSample (f : SampleRule m k t s) : Rule m k t :=
  fun n hn σ => {
    mass := fun S => (∑ I : Committee n (min s n), (f n hn I (fun i => σ i.val)).mass S) /
      (Fintype.card (Committee n (min s n)) : ℝ)
    nonneg := fun S => div_nonneg
      (sum_nonneg fun I _ => (f n hn I (fun i => σ i.val)).nonneg S) (Nat.cast_nonneg _)
    total := by
      have hb : min s n ≤ (univ : Finset (Fin n)).card := by
        rw [card_univ, Fintype.card_fin]
        exact min_le_right _ _
      obtain ⟨I, _, hI⟩ := exists_subset_card_eq hb
      have hpos : 0 < Fintype.card (Committee n (min s n)) :=
        Fintype.card_pos_iff.mpr ⟨⟨I, hI⟩⟩
      rw [← sum_div, sum_comm]
      simp only [Lottery.total, sum_const, card_univ, nsmul_eq_mul, mul_one]
      exact div_self (Nat.cast_pos.mpr hpos).ne'
  }

private lemma simulate_moment (f : SampleRule m k t s) (hn : 0 < n)
    (σ : Profile m t n) (u : Utility m n) (p : ℝ) :
    moment p u (simulateSample f n hn σ) = observed f hn σ u p := by
  simp only [moment, simulateSample, observed, div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]

/-- Every census lower bound holds at every sample size. -/
theorem lower_sample {p D : ℝ} (h : Lower m k t p D) : SampleLower m k t s p D := by
  intro f
  obtain ⟨n, hn, σ, u, Y, hu, hy, hb⟩ := h (simulateSample f)
  rw [simulate_moment] at hb
  exact ⟨n, hn, σ, u, Y, hu, hy, hb⟩

end Voting
