import Voting.Defs
import Voting.Light
import Mathlib.Data.Fin.Embedding

/-! Distinct first choices conceal a low-probability optimal committee. -/
open Finset
noncomputable section
namespace Voting

variable {m k t n : ℕ}

private def headProfile (g : Fin n ↪ Fin m) (ht : 0 < t) (htm : t ≤ m) :
    Profile m t n := fun i =>
  (Fin.castLEEmb htm).trans
    (Equiv.swap (Fin.castLEEmb htm ⟨0, ht⟩) (g i)).toEmbedding

private def headUtility (g : Fin n ↪ Fin m) (I : Finset (Fin n)) : Utility m n :=
  fun i a => if i ∈ I then (if a = g i then 1 else 0) else 1 / (m : ℝ)

private lemma head_valid (g : Fin n ↪ Fin m) (I : Finset (Fin n))
    (ht : 0 < t) (htm : t ≤ m) :
    Valid (headProfile g ht htm) (headUtility g I) := by
  have hm := Nat.cast_pos (α := ℝ) |>.mpr (ht.trans_le htm)
  refine ⟨?_, ?_, ?_⟩
  · intro i a
    unfold headUtility
    split
    · split <;> simp
    · exact div_nonneg zero_le_one hm.le
  · intro i
    by_cases hi : i ∈ I
    · simp [headUtility, hi]
    · simp [headUtility, hi, hm.ne']
  · intro i r a h
    have hzero : headProfile g ht htm i ⟨0, ht⟩ = g i := by
      change Equiv.swap (Fin.castLEEmb htm ⟨0, ht⟩) (g i) (Fin.castLEEmb htm ⟨0, ht⟩) = g i
      exact Equiv.swap_apply_left _ _
    by_cases hi : i ∈ I
    · by_cases hr : r = ⟨0, ht⟩
      · rw [hr, hzero]
        by_cases ha : a = g i <;> simp [headUtility, hi, ha]
      · have hr0 : (⟨0, ht⟩ : Fin t) < r :=
          show 0 < r.val from Nat.pos_of_ne_zero fun heq => hr (Fin.ext heq)
        have hne : a ≠ g i :=
          fun ha => h ⟨0, ht⟩ hr0 (hzero.trans ha.symm)
        simp only [headUtility, ite_eq_left hi, ite_eq_right hne]
        split <;> simp
    · simp [headUtility, hi]

private def inHead (g : Fin n ↪ Fin m) (i : Fin n) (S : Committee m k) : ℝ :=
  if g i ∈ S.val then 1 else 0

private lemma heads_disjoint (g : Fin n ↪ Fin m) (S : Committee m k) :
    ∑ i, inHead g i S ≤ k := by
  let J := univ.filter fun i => g i ∈ S.val
  have hsub : J.map g ⊆ S.val := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
    exact (mem_filter.mp hi).2
  have hc := card_le_card hsub
  rw [card_map, S.property] at hc
  unfold inHead
  rw [sum_boole]
  exact Nat.cast_le.mpr hc

private lemma heads_light (g : Fin n ↪ Fin m) (hn : 0 < n) (hkn : k ≤ n)
    (μ : Lottery m k) :
    ∃ I : Finset (Fin n), I.card = k ∧
      (∑ S, μ.mass S * ∑ i ∈ I, inHead g i S) ≤ (k : ℝ)^2 / n := by
  let w (i : Fin n) := ∑ S, μ.mass S * inHead g i S
  have htotal : ∑ i, w i ≤ k := by
    unfold w
    rw [sum_comm]
    calc
      _ ≤ ∑ S, μ.mass S * k := by
        apply sum_le_sum
        intro S _
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (heads_disjoint g S) (μ.nonneg S)
      _ = _ := by rw [← sum_mul, μ.total, one_mul]
  obtain ⟨I, _, hc, hb⟩ := light univ k (by simpa using hkn) w
  rw [card_univ, Fintype.card_fin] at hb
  refine ⟨I, hc, ?_⟩
  simp_rw [mul_sum]
  rw [sum_comm, le_div_iff₀ (Nat.cast_pos.mpr hn), mul_comm, sq]
  exact hb.trans (mul_le_mul_of_nonneg_left htotal (Nat.cast_nonneg _))

private lemma head_expected (g : Fin n ↪ Fin m) (I : Finset (Fin n))
    (hk : 0 < k) (μ : Lottery m k) :
    moment 1 (headUtility g I) μ ≤ (n : ℝ) / m + ∑ S, μ.mass S * ∑ i ∈ I, inHead g i S := by
  have hu (S : Committee m k) :
      welfare (headUtility g I) S ≤ (n : ℝ) / m + ∑ i ∈ I, inHead g i S := by
    have hS : S.val.Nonempty := card_pos.mp (S.property.symm ▸ hk)
    have hm : 0 ≤ 1 / (m : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ i, (1 / (m : ℝ) + if i ∈ I then inHead g i S else 0) := by
        apply sum_le_sum
        intro i _
        unfold value
        rw [dite_eq_left hS]
        apply sup'_le
        intro a ha
        by_cases hi : i ∈ I
        · by_cases hx : a = g i
          · subst a
            simp [headUtility, inHead, hi, ha]
          · simp only [headUtility, ite_eq_left hi, ite_eq_right hx, inHead]
            exact add_nonneg hm (by split <;> simp)
        · simp [headUtility, hi]
      _ = _ := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_div_assoc, mul_one, ← sum_filter]
        simp
  unfold moment
  simp_rw [Real.rpow_one]
  calc
    _ ≤ ∑ S, μ.mass S * ((n : ℝ) / m + ∑ i ∈ I, inHead g i S) :=
      sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hu S) (μ.nonneg S)
    _ = _ := by
      simp_rw [mul_add]
      rw [sum_add_distrib, ← sum_mul, μ.total, one_mul]

/-- This bound already holds when every voter reports a complete ranking. -/
theorem headLower {m k t : ℕ} (hk : 0 < k) (hkm : k ≤ m) (ht : 0 < t) (htm : t ≤ m) :
    Lower m k t 1 (min ((m : ℝ) / k) (Real.sqrt m) / 8) := by
  intro f
  obtain ⟨n, hkn, hnm, hb⟩ := balance hk hkm
  have hn := hk.trans_le hkn
  let g := Fin.castLEEmb hnm
  let σ := headProfile g ht htm
  let μ := f n hn σ
  obtain ⟨I, hc, hI⟩ := heads_light g hn hkn μ
  let Y : Committee m k := ⟨I.map g, by rw [card_map, hc]⟩
  let u := headUtility g I
  have hv : Valid σ u := head_valid g I ht htm
  have hY : Y.val.Nonempty := card_pos.mp (Y.property.symm ▸ hk)
  have hW : (k : ℝ) ≤ welfare u Y := by
    calc
      _ = ∑ i : Fin n, if i ∈ I then (1 : ℝ) else 0 := by simp [hc]
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        unfold value
        rw [dite_eq_left hY]
        by_cases hi : i ∈ I
        · have hgi : g i ∈ Y.val := mem_map.mpr ⟨i, hi, rfl⟩
          exact le_sup'_of_le _ hgi (by simp [u, headUtility, hi])
        · obtain ⟨a, ha⟩ := hY
          rw [ite_eq_right hi]
          exact le_sup'_of_le _ ha (hv.nonneg i a)
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  refine ⟨n, hn, σ, u, Y, hv, hk'.trans_le hW, ?_⟩
  rw [Real.rpow_one]
  have hE : moment 1 u μ ≤ (n : ℝ) / m + (k : ℝ)^2 / n :=
    (head_expected g I hk μ).trans (add_le_add le_rfl hI)
  have hmin : 0 ≤ min ((m : ℝ) / k) (Real.sqrt m) :=
    le_min (div_nonneg (Nat.cast_nonneg _) hk'.le) (Real.sqrt_nonneg _)
  change _ * moment 1 u μ ≤ welfare u Y
  linarith only [mul_le_mul_of_nonneg_left hE hmin, hb, hk', hW]

end Voting
