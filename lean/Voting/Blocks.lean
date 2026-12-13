import Voting.Defs
import Mathlib.Data.Fintype.BigOperators

/-! Equal-size layers divided into disjoint slots at dyadic scales. -/

open Finset
namespace Voting

private abbrev Slot (d : ℕ) := Σ j : Fin d, Fin (2 ^ j.val)

-- Layer j uses the half-open interval [2^j, 2^(j+1)).
private def code {d : ℕ} (i : Slot d) : ℕ := 2 ^ i.1.val + i.2.val

private lemma code_lt {d : ℕ} (i : Slot d) : code i < 2 ^ (i.1.val + 1) := by
  rw [code, pow_succ, mul_two]
  exact Nat.add_lt_add_left i.2.isLt _

private lemma code_mono {d : ℕ} {i j : Slot d} (h : i.1.val < j.1.val) :
    code i < code j := by
  apply (code_lt i).trans_le
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (Nat.le_add_right _ _)

private lemma code_injective {d : ℕ} : Function.Injective (code (d := d)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact (ne_of_lt (code_mono (i := ⟨i, a⟩) (j := ⟨j, b⟩) hij) h).elim
  · have eq : i = j := Fin.ext hij
    subst j
    have hab : a = b := Fin.ext (Nat.add_left_cancel h)
    rw [hab]
  · exact (ne_of_lt (code_mono (i := ⟨j, b⟩) (j := ⟨i, a⟩) hij) h.symm).elim

private lemma prefix_card {d : ℕ} (i : Slot d) :
    (univ.filter fun j : Slot d => j.1.val ≤ i.1.val).card ≤ 2 * 2 ^ i.1.val := by
  calc
    _ ≤ (range (2 ^ (i.1.val + 1))).card := by
      refine card_le_card_of_injOn code ?_ code_injective.injOn
      intro j hj
      exact mem_range.mpr ((code_lt j).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (mem_filter.mp hj).2)))
    _ = _ := by rw [card_range, pow_succ, mul_comm]

/-- Each layer has M candidates. Its slots are equal in size and the total
number of slots up to a given layer is at most twice that layer's count. -/
theorem blocks (d M m : ℕ) (hd : 0 < d) (hM : M = d * 2 ^ (4 * d)) (hm : d * M ≤ m) :
    ∃ I : Type, ∃ _inst : Fintype I, ∃ rank b : I → ℕ,
      (∀ i, 0 < b i) ∧ (∑ i, b i) = d * M ∧ (∀ i, 2 ^ (rank i) * b i = M) ∧
      (∀ i, rank i < d) ∧
      (∀ i, (univ.filter fun j => rank j ≤ rank i).card ≤ 2 * 2 ^ (rank i)) ∧
      Nonempty ((Σ i, Fin (b i)) ↪ Fin m) := by
  let size (j : Fin d) := d * 2 ^ (4 * d - j.val)
  let b (i : Slot d) := size i.1
  have layer (j : Fin d) : 2 ^ j.val * size j = M := by
    have hj : j.val ≤ 4 * d := by omega
    unfold size
    rw [hM, mul_left_comm, ← pow_add, Nat.add_sub_of_le hj]
  have total : (∑ i, b i) = d * M := by
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ _j : Fin d, M := by
        apply sum_congr rfl
        intro j _
        change (∑ _ : Fin (2 ^ j.val), size j) = M
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, layer]
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨Slot d, inferInstance, fun i => i.1.val, b, ?_, total,
    fun i => layer i.1, fun i => i.1.isLt, prefix_card, ?_⟩
  · intro i
    exact Nat.mul_pos hd (Nat.pow_pos (by decide))
  · apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_sigma, Fintype.card_fin, total] using hm

end Voting
