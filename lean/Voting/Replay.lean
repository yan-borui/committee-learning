import Voting.Defs
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-! A uniform sample without replacement can supply a stream of independent
uniform draws. Couple the stream to a uniform superset of the voters drawn,
then reverse the conditioning. No ballot or utility is used in the coupling. -/

open Finset
noncomputable section
namespace Voting
namespace Replay

variable {n d r : ℕ}

private def rename (π : Equiv.Perm (Fin n)) : Equiv.Perm (Committee n d) where
  toFun I := ⟨I.val.map π.toEmbedding, by rw [card_map, I.property]⟩
  invFun I := ⟨I.val.map π.symm.toEmbedding, by rw [card_map, I.property]⟩
  left_inv I := by
    apply Subtype.ext
    ext i
    simp
  right_inv I := by
    apply Subtype.ext
    ext i
    simp

private def streamPerm (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin r → Fin n) where
  toFun v j := π (v j)
  invFun v j := π.symm (v j)
  left_inv v := by ext; simp
  right_inv v := by ext; simp

private def covers (I : Committee n d) (v : Fin r → Fin n) : ℝ :=
  if ∀ j, v j ∈ I.val then 1 else 0

private lemma covers_rename (π : Equiv.Perm (Fin n)) (I : Committee n d) (v : Fin r → Fin n) :
    covers (rename π I) (streamPerm π v) = covers I v := by
  simp [covers, rename, streamPerm]

/-- Conditional on a proposed stream, choose a uniform sample containing it. -/
def weight (I : Committee n d) (v : Fin r → Fin n) : ℝ :=
  covers I v / ∑ J : Committee n d, covers J v

private lemma covers_nonneg (I : Committee n d) (v : Fin r → Fin n) : 0 ≤ covers I v := by
  unfold covers
  split <;> simp

theorem weight_total (hr : r ≤ d ∨ n = d) (hd : d ≤ n) (v : Fin r → Fin n) :
    ∑ I : Committee n d, weight I v = 1 := by
  let A := univ.image v
  have hAn : A.card ≤ n := by simpa using card_le_univ A
  have hAd : A.card ≤ d := by
    rcases hr with h | h
    · exact card_image_le.trans (by simpa using h)
    · exact hAn.trans h.le
  obtain ⟨I, hI, _, hcard⟩ := exists_subsuperset_card_eq (subset_univ A) hAd
    (by simpa using hd : d ≤ (univ : Finset (Fin n)).card)
  have hpos : 0 < ∑ J : Committee n d, covers J v := by
    refine sum_pos' (fun J _ => covers_nonneg J v) ⟨⟨I, hcard⟩, mem_univ _, ?_⟩
    have hi : ∀ j, v j ∈ I := fun j => hI (mem_image_of_mem _ (mem_univ j))
    simp [covers, hi]
  unfold weight
  rw [← sum_div, div_self hpos.ne']

theorem weight_eq (I J : Committee n d) :
    ∑ v : Fin r → Fin n, weight I v = ∑ v : Fin r → Fin n, weight J v := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_map_finset_eq I.val J.val (I.property.trans J.property.symm)
  have hIJ : J = rename π I := Subtype.ext hπ.symm
  rw [hIJ, ← Equiv.sum_comp (streamPerm π) (fun v : Fin r → Fin n => weight (rename π I) v)]
  refine sum_congr rfl fun v _ => ?_
  unfold weight
  rw [covers_rename, ← Equiv.sum_comp (rename π) (fun K : Committee n d => covers K (streamPerm π v))]
  simp only [covers_rename]

theorem weight_nonneg (I : Committee n d) (v : Fin r → Fin n) : 0 ≤ weight I v :=
  div_nonneg (covers_nonneg I v) (sum_nonneg fun J _ => covers_nonneg J v)

theorem weight_outside (I : Committee n d) (v : Fin r → Fin n) (j : Fin r)
    (hj : v j ∉ I.val) : weight I v = 0 := by
  have h : ¬∀ i, v i ∈ I.val := fun h => hj (h j)
  simp [weight, covers, h]

end Replay

/-- Given only the sampled subset I, the law q I is supported on streams
of sampled voters. Averaging over I gives the uniform product distribution.
The statement allows repetitions, zero draws, and budgets exceeding n. -/
theorem sampleReplay {n r s : ℕ} (hn : 0 < n) (hr : r ≤ s) :
    ∃ q : Committee n (min s n) → (Fin r → Fin n) → ℝ,
      (∀ I v, 0 ≤ q I v) ∧ (∀ I, ∑ v, q I v = 1) ∧
      (∀ I v j, v j ∉ I.val → q I v = 0) ∧
      ∀ v, (∑ I, q I v) / (Fintype.card (Committee n (min s n)) : ℝ) =
        1 / (Fintype.card (Fin r → Fin n) : ℝ) := by
  let C := Committee n (min s n)
  let V := Fin r → Fin n
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hV : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd := min_le_right s n
  obtain ⟨I₀, _, hi⟩ := exists_subset_card_eq
    (by simp : min s n ≤ (univ : Finset (Fin n)).card)
  have hC : 0 < (Fintype.card C : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨I₀, hi⟩⟩)
  have hrd : r ≤ min s n ∨ n = min s n := by omega
  have hsum (v : V) : ∑ I : C, Replay.weight I v = 1 := Replay.weight_total hrd hd v
  let a := (Fintype.card C : ℝ) / Fintype.card V
  refine ⟨fun I v => a * Replay.weight I v,
    fun I v => mul_nonneg (div_nonneg hC.le hV.le) (Replay.weight_nonneg I v), ?_, ?_, ?_⟩
  · intro I
    have h : (Fintype.card C : ℝ) * (∑ v : V, Replay.weight I v) = Fintype.card V := by
      calc
        _ = ∑ _ : C, (∑ v : V, Replay.weight I v) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
        _ = ∑ J : C, (∑ v : V, Replay.weight J v) :=
          sum_congr rfl (fun J _ => Replay.weight_eq I J)
        _ = _ := by rw [sum_comm]; simp only [hsum, sum_const, card_univ, nsmul_eq_mul, mul_one]
    change ∑ v : V, a * Replay.weight I v = 1
    unfold a
    rw [← mul_sum, div_mul_eq_mul_div, h, div_self hV.ne']
  · intro I v j hj
    simp only [Replay.weight_outside I v j hj, mul_zero]
  · intro v
    change (∑ I : C, a * Replay.weight I v) / (Fintype.card C : ℝ) = 1 / (Fintype.card V : ℝ)
    unfold a
    rw [← mul_sum, hsum v, mul_one]
    field_simp

end Voting
