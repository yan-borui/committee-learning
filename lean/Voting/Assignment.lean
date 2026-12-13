import Voting.Defs

/-! Welfare accounting for any subset of voters and any assigned representatives. -/
open Finset
noncomputable section
namespace Voting

variable {m n k t : ℕ} {σ : Profile m t n} {u : Utility m n}

/-- Total assigned utility in the group represented by candidate a. -/
def assigned (u : Utility m n) (c : Fin n → Fin m) (I : Finset (Fin n)) (a : Fin m) : ℝ :=
  ∑ i ∈ I, if c i = a then u i a else 0

/-- Probability that the lottery includes a given candidate. -/
def inclusion (μ : Lottery m k) (a : Fin m) : ℝ :=
  ∑ S, if a ∈ S.val then μ.mass S else 0

private lemma assigned_on (u : Utility m n) (c : Fin n → Fin m) (I : Finset (Fin n))
    (A : Finset (Fin m)) :
    ∑ a ∈ A, assigned u c I a = ∑ i ∈ I, if c i ∈ A then u i (c i) else 0 := by
  unfold assigned
  rw [sum_comm]
  simp only [sum_ite_eq]

/-- Each voter contributes the utility of her assigned representative exactly once. -/
theorem assigned_sum (u : Utility m n) (c : Fin n → Fin m) (I : Finset (Fin n)) :
    ∑ a, assigned u c I a = ∑ i ∈ I, u i (c i) := by
  simp only [assigned_on, mem_univ, ite_true]

private lemma selected_welfare (hu : Valid σ u) (c : Fin n → Fin m) (I : Finset (Fin n))
    (S : Committee m k) : ∑ a ∈ S.val, assigned u c I a ≤ welfare u S := by
  have hval (i : Fin n) : 0 ≤ value (u i) S.val := by
    unfold value
    split
    · next h =>
        obtain ⟨a, ha⟩ := h
        exact (hu.nonneg i a).trans (Finset.le_sup' (u i) ha)
    · exact le_rfl
  rw [assigned_on, welfare]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun i _ _ => hval i))
  refine sum_le_sum fun i _ => ?_
  by_cases hi : c i ∈ S.val
  · rw [ite_eq_left hi, value, dite_eq_left (show S.val.Nonempty from ⟨c i, hi⟩)]
    exact Finset.le_sup' (u i) hi
  · rw [ite_eq_right hi]
    exact hval i

private lemma selected_powers (hu : Valid σ u) (c : Fin n → Fin m) (I : Finset (Fin n))
    (S : Committee m k) {p : ℝ} (hp : 1 ≤ p) :
    ∑ a ∈ S.val, assigned u c I a ^ p ≤ welfare u S ^ p := by
  let z := assigned u c I
  have hz (a : Fin m) : 0 ≤ z a := by
    refine sum_nonneg fun i _ => ?_
    split
    · exact hu.nonneg i a
    · exact le_rfl
  have htotal : ∑ a ∈ S.val, z a ≤ welfare u S := selected_welfare hu c I S
  have hw := (sum_nonneg fun a _ => hz a).trans htotal
  have hpow {x : ℝ} (hx : 0 ≤ x) : x ^ p = x * x ^ (p - 1) := by
    have heq : 1 + (p - 1) = p := by rw [add_comm, sub_add_cancel]
    have hp' : 0 < p := zero_lt_one.trans_le hp
    simpa only [heq] using Real.rpow_one_add' hx (show 1 + (p - 1) ≠ 0 by rw [heq]; exact hp'.ne')
  calc
    _ ≤ ∑ a ∈ S.val, z a * welfare u S ^ (p - 1) := by
      refine sum_le_sum fun a ha => ?_
      rw [hpow (hz a)]
      have hle := (single_le_sum (fun b _ => hz b) ha).trans htotal
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hz a) hle (sub_nonneg.mpr hp)) (hz a)
    _ = (∑ a ∈ S.val, z a) * welfare u S ^ (p - 1) := (sum_mul _ _ _).symm
    _ ≤ welfare u S * welfare u S ^ (p - 1) :=
      mul_le_mul_of_nonneg_right htotal (Real.rpow_nonneg hw _)
    _ = _ := (hpow hw).symm

/-- Inclusion probabilities control the raw welfare moment for every lottery.
No independence among the events of selecting different candidates is needed. -/
theorem assigned_moment (hu : Valid σ u) (c : Fin n → Fin m) (I : Finset (Fin n))
    (μ : Lottery m k) {p : ℝ} (hp : 1 ≤ p) :
    ∑ a, inclusion μ a * assigned u c I a ^ p ≤ moment p u μ := by
  simp only [inclusion, sum_mul, ite_mul, zero_mul]
  rw [sum_comm, moment]
  refine sum_le_sum fun S _ => ?_
  rw [sum_ite_mem, univ_inter, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (selected_powers hu c I S hp) (μ.nonneg S)

end Voting
