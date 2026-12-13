import Voting.Defs
import Mathlib.Data.Fin.Tuple.Sort

/-! A single report compatible with all the nested sets of named candidates. -/
open Finset
noncomputable section
namespace Voting

/-- Sort by the earliest level naming each candidate, with unnamed candidates last.
The same report works for every cutoff, even if names occur more than once. -/
theorem arrange {I : Type} [Fintype I] {m n t : ℕ} (htm : t ≤ m)
    (rank : I → ℕ) (v : Fin n → I → Fin m) :
    ∃ σ : Profile m t n, ∀ i (r : Fin t) a,
      (∀ j : Fin t, j < r → σ i j ≠ a) → ∀ d : ℕ,
      (∃ l : I, rank l ≤ d ∧ v i l = a) →
        ∃ l : I, rank l ≤ d ∧ v i l = σ i r := by
  let first (i : Fin n) (a : Fin m) : WithTop ℕ :=
    (univ.filter (fun l => v i l = a)).inf (fun l => WithTop.some (rank l))
  have level (i : Fin n) (a : Fin m) (d : ℕ) :
      first i a ≤ WithTop.some d ↔ ∃ l, rank l ≤ d ∧ v i l = a := by
    refine (Finset.inf_le_iff (s := univ.filter (fun l => v i l = a))
      (f := fun l => WithTop.some (rank l)) (WithTop.coe_lt_top d)).trans ?_
    simp only [mem_filter, mem_univ, true_and, WithTop.coe_le_coe, and_comm]
  let order (i : Fin n) := Tuple.sort (first i)
  let σ : Profile m t n := fun i => (Fin.castLEEmb htm).trans (order i).toEmbedding
  refine ⟨σ, ?_⟩
  intro i r a ha d hd
  obtain ⟨q, rfl⟩ := (order i).surjective a
  have hr : Fin.castLE htm r ≤ q := by
    by_contra! h
    have hqr : q.val < r.val := h
    exact ha ⟨q.val, hqr.trans r.isLt⟩ hqr rfl
  exact (level i _ d).mp ((Tuple.monotone_sort (first i) hr).trans ((level i _ d).mpr hd))

end Voting
