import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Choice of a low-mass hidden committee and the size of its ambient block. -/
open Finset
noncomputable section
namespace Voting

/-- Repeatedly taking a minimum gives a subset with no larger mean weight.
The cross-multiplied form includes the empty set. -/
theorem light {α : Type} [DecidableEq α] (A : Finset α) (k : ℕ) (hk : k ≤ A.card)
    (w : α → ℝ) : ∃ S : Finset α, S ⊆ A ∧ S.card = k ∧
      (A.card : ℝ) * ∑ i ∈ S, w i ≤ (k : ℝ) * ∑ i ∈ A, w i := by
  induction k generalizing A with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨a, ha, hmin⟩ := A.exists_min_image w (card_pos.mp (by omega))
    have hc := card_erase_add_one ha
    obtain ⟨S, hs, hcard, hsum⟩ := ih (A.erase a) (by omega)
    have hn : a ∉ S := fun h => notMem_erase a A (hs h)
    refine ⟨insert a S, insert_subset ha (hs.trans (erase_subset a A)), ?_, ?_⟩
    · rw [card_insert_of_notMem hn, hcard]
    have hrest : (∑ _i ∈ A.erase a \ S, w a) ≤ ∑ i ∈ A.erase a \ S, w i :=
      sum_le_sum fun i hi => hmin i (mem_erase.mp (mem_sdiff.mp hi).1).2
    rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs),
      hcard, sum_sdiff_eq_sub hs] at hrest
    rw [sum_insert hn, ← sum_erase_add A w ha, ← hc, Nat.cast_add,
      Nat.cast_one, Nat.cast_succ]
    linarith only [hsum, hrest]

/-- Choose an integer between k and m that controls both terms in the lower bound. -/
theorem balance {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    ∃ n : ℕ, k ≤ n ∧ n ≤ m ∧
      min ((m : ℝ) / k) (Real.sqrt m) * ((n : ℝ) / m + (k : ℝ)^2 / n) ≤ 4 * k := by
  let s := Real.sqrt m
  let x := min ((m : ℝ) / k) s
  let n := min m (k * ⌈s⌉₊)
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr (hk.trans_le hkm)
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ m by omega))
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have hc : 1 ≤ ⌈s⌉₊ := by exact_mod_cast hs.trans (Nat.le_ceil s)
  have hkn : k ≤ n := le_min hkm (by simpa using Nat.mul_le_mul_left k hc)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (hk.trans_le hkn)
  have hx : x ≤ s := min_le_right _ _
  have hnlo : x * k ≤ (n : ℝ) := by
    unfold n
    rw [Nat.cast_min, Nat.cast_mul]
    exact le_min ((le_div_iff₀ hk').mp (min_le_left _ _))
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hx.trans (Nat.le_ceil s)) hk'.le)
  have hnhi : (n : ℝ) ≤ k * (2 * s) := by
    calc
      _ ≤ ((k * ⌈s⌉₊ : ℕ) : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
      _ ≤ _ := by
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left (by linarith [Nat.ceil_lt_add_one hs0]) hk'.le
  have hfirst : x * ((n : ℝ) / m) ≤ 2 * k := by
    rw [← mul_div_assoc, div_le_iff₀ hm']
    calc
      _ ≤ s * (k * (2 * s)) := mul_le_mul hx hnhi hn'.le hs0
      _ = 2 * (k : ℝ) * s^2 := by ring
      _ = _ := by rw [show s^2 = m from Real.sq_sqrt hm'.le]
  have hsecond : x * ((k : ℝ)^2 / n) ≤ k := by
    rw [← mul_div_assoc, div_le_iff₀ hn']
    calc
      _ = (k : ℝ) * (x * k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnlo hk'.le
  refine ⟨n, hkn, min_le_left _ _, ?_⟩
  rw [mul_add]
  linarith only [hfirst, hsecond, hk']

end Voting
