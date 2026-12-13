import Voting.Defs
import Mathlib.Order.Interval.Finset.Fin

/-! Harmonic weights on a complete ballot. Positions in Fin m start at zero. -/
open Finset
noncomputable section
namespace Voting

variable {m n : ℕ}

def harmonicSum (m : ℕ) : ℝ := ∑ r : Fin m, 1 / ((r.val : ℝ) + 1)

def rankWeight (b : Fin m ↪ Fin m) (c : Fin m) : ℝ :=
  ∑ r : Fin m, if b r = c then 1 / ((r.val : ℝ) + 1) else 0

theorem harmonicSum_pos (hm : 0 < m) : 0 < harmonicSum m := by
  unfold harmonicSum
  exact sum_pos (fun _ _ => by positivity) ⟨⟨0, hm⟩, mem_univ _⟩

theorem rankWeight_nonneg (b : Fin m ↪ Fin m) (c : Fin m) :
    0 ≤ rankWeight b c := by
  unfold rankWeight
  apply sum_nonneg
  intro r _
  split <;> positivity

theorem rankWeight_sum (b : Fin m ↪ Fin m) :
    ∑ c, rankWeight b c = harmonicSum m := by
  unfold rankWeight harmonicSum
  rw [sum_comm]
  simp

/-- Every name up to and including c has at least its utility.
The unit-sum condition bounds their total by one. -/
theorem utility_le_rankWeight {σ : Profile m m n} {u : Utility m n}
    (hu : Valid σ u) (i : Fin n) (c : Fin m) :
    u i c ≤ rankWeight (σ i) c := by
  obtain ⟨r, rfl⟩ := Finite.surjective_of_injective (σ i).injective c
  have hprefix (j : Fin m) (hj : j ∈ Iic r) : u i (σ i r) ≤ u i (σ i j) :=
    hu.top i j (σ i r) fun l hl he =>
      (ne_of_lt (hl.trans_le (mem_Iic.mp hj))) ((σ i).injective he)
  have htotal : u i (σ i r) * ((r.val : ℝ) + 1) ≤ 1 := by
    calc
      _ = ∑ _j ∈ Iic r, u i (σ i r) := by
        rw [sum_const, Fin.card_Iic, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]
      _ ≤ ∑ j ∈ Iic r, u i (σ i j) := sum_le_sum hprefix
      _ = ∑ a ∈ (Iic r).image (σ i), u i a := (sum_image (σ i).injective.injOn).symm
      _ ≤ ∑ a, u i a := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => hu.nonneg i a
      _ = 1 := hu.unit i
  unfold rankWeight
  rw [sum_eq_single_of_mem r (mem_univ _)]
  · rw [ite_eq_left rfl]
    exact (le_div_iff₀ (by positivity)).mpr htotal
  · intro j _ hj
    exact ite_eq_right (fun he => hj ((σ i).injective he))

end Voting
