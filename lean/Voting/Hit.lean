import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Ring

/-! A committee lottery obtained by completing the range of independent uniform draws. -/

open Finset
noncomputable section
namespace Voting

private lemma miss_power (a b k : ℕ) :
    (a + b + k * b) * a ^ k ≤ (a + b) * (a + b) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = ((a + b + k * b + b) * a) * a ^ k := by rw [pow_succ]; ring
      _ ≤ ((a + b) * (a + b + k * b)) * a ^ k := by
        apply Nat.mul_le_mul_right
        rw [show (a + b) * (a + b + k * b) =
          (a + b + k * b + b) * a + (k + 1) * b ^ 2 by ring]
        exact Nat.le_add_right _ _
      _ ≤ (a + b) * ((a + b) * (a + b) ^ k) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

private lemma lottery_sum {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (g : B → ℝ) :
    (∑ b, ((∑ a, if f a = b then (1 : ℝ) else 0) / Fintype.card A) * g b) =
      (∑ a, g (f a)) / Fintype.card A := by
  simp_rw [div_mul_eq_mul_div, sum_mul, ite_mul, one_mul, zero_mul]
  rw [← sum_div, sum_comm]
  simp

private lemma hit_count {m k : ℕ} (T : Finset (Fin m))
    (H : (Fin k → Fin m) → Prop) [DecidablePred H]
    (hH : ∀ f i, f i ∈ T → H f) :
    (k * T.card) * m ^ k ≤ (m + k * T.card) * (univ.filter H).card := by
  let M := univ.filter (fun f => ¬ H f)
  -- A draw missing T is a function into the complement of T.
  let avoid : ↥M → Fin k → ↥(Tᶜ) := fun f i =>
    ⟨f.val i, mem_compl.mpr fun h => (mem_filter.mp f.property).2 (hH f.val i h)⟩
  have hi : Function.Injective avoid := by
    intro f g h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  have hM : M.card ≤ (Tᶜ).card ^ k := by
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective avoid hi
  have hc : (Tᶜ).card + T.card = m := by
    simpa only [Fintype.card_fin] using T.card_compl_add_card
  have hp := miss_power (Tᶜ).card T.card k
  rw [hc] at hp
  have htotal : (univ.filter H).card + M.card = m ^ k := by
    rw [show M = univ.filter (fun f => ¬ H f) from rfl,
      card_filter_add_card_filter_not, card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin]
  calc
    _ = (m + k * T.card) * m ^ k - m * m ^ k := by rw [add_mul, Nat.add_sub_cancel_left]
    _ ≤ _ := Nat.sub_le_iff_le_add.mpr (by
      rw [← htotal, mul_add]
      apply Nat.add_le_add_left
      rw [htotal]
      exact (Nat.mul_le_mul_left _ hM).trans hp)

/-- A single distribution on size-k committees gives a coverage guarantee for every target set. -/
theorem hit {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    ∃ p : {S : Finset (Fin m) // S.card = k} → ℝ,
      (∀ S, 0 ≤ p S) ∧ (∑ S, p S) = 1 ∧
      ∀ T : Finset (Fin m), (k : ℝ) * T.card ≤
        ((m : ℝ) + (k : ℝ) * T.card) *
          ∑ S, p S * (if ∃ a ∈ T, a ∈ S.val then (1 : ℝ) else 0) := by
  let B := {S : Finset (Fin m) // S.card = k}
  have hex : ∀ f : Fin k → Fin m, ∃ S : B, ∀ i, f i ∈ S.val := by
    intro f
    have hs : (univ.image f).card ≤ k := card_image_le.trans (by simp)
    obtain ⟨s, hsub, hcard⟩ := exists_superset_card_eq hs (by simpa using hkm)
    exact ⟨⟨s, hcard⟩, fun i => hsub (mem_image_of_mem _ (mem_univ i))⟩
  choose F hF using hex
  have hc : Fintype.card (Fin k → Fin m) = m ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hd : 0 < (Fintype.card (Fin k → Fin m) : ℝ) := by
    rw [hc]
    exact_mod_cast Nat.pow_pos (hk.trans_le hkm) (n := k)
  refine ⟨fun S => (∑ f, if F f = S then (1 : ℝ) else 0) /
    Fintype.card (Fin k → Fin m), ?_, ?_, ?_⟩
  · intro S
    exact div_nonneg (sum_nonneg fun _ _ => by split <;> simp) hd.le
  · simpa only [mul_one, sum_const, card_univ, nsmul_one, div_self hd.ne'] using
      lottery_sum F (fun _ => 1)
  · intro T
    let H (f : Fin k → Fin m) := ∃ a ∈ T, a ∈ (F f).val
    have hH : ∀ f i, f i ∈ T → H f := fun f i hi => ⟨f i, hi, hF f i⟩
    rw [lottery_sum F (fun S => if ∃ a ∈ T, a ∈ S.val then 1 else 0),
      sum_boole, ← mul_div_assoc, le_div_iff₀ hd, hc]
    exact_mod_cast hit_count T H hH

end Voting
