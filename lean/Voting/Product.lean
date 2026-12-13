import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-! A finite electorate realizing uniform first and second marginals exactly. -/
open Finset
noncomputable section
namespace Voting

/-- Permutations transporting the specified fiber to each other fiber show
that its size times the number of fibers is the entire population. -/
private lemma uniformFiber {X Y : Type} [Fintype Y] [DecidableEq Y] {n : ℕ}
    (v : Fin n ≃ X) (f : X → Y) (a : Y)
    (move : ∀ c : Y, ∃ τ : X ≃ X, ∀ x, f x = a ↔ f (τ x) = c) :
    (univ.filter fun h => f (v h) = a).card * Fintype.card Y = n := by
  symm
  calc
    n = (univ : Finset (Fin n)).card := by simp
    _ = ∑ c : Y, (univ.filter fun h => f (v h) = c).card :=
      card_eq_sum_card_fiberwise (f := fun h => f (v h)) (fun _ _ => mem_univ _)
    _ = ∑ _c : Y, (univ.filter fun h => f (v h) = a).card := by
      apply sum_congr rfl
      intro c _
      obtain ⟨τ, hτ⟩ := move c
      symm
      apply card_equiv (v.trans (τ.trans v.symm))
      intro i
      simpa only [mem_filter, mem_univ, true_and, Equiv.trans_apply,
        Equiv.apply_symm_apply] using hτ (v i)
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul, Nat.mul_comm]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Index all assignments of one category per coordinate. Swapping two
categories at a coordinate preserves all the other coordinates. -/
theorem independent (b : I → ℕ) (hb : ∀ i, 0 < b i) :
    ∃ (n : ℕ) (_ : 0 < n) (v : Fin n → (i : I) → Fin (b i)),
      (∀ (i : I) (a : Fin (b i)),
        ((univ.filter fun h => v h i = a).card : ℝ) * b i = n) ∧
      (∀ (i j : I) (_ : i ≠ j) (a : Fin (b i)) (c : Fin (b j)),
        ((univ.filter fun h => v h i = a ∧ v h j = c).card : ℝ) * b i * b j = n) := by
  let X := (i : I) → Fin (b i)
  let n := Fintype.card X
  let v : Fin n ≃ X := (Fintype.equivFin X).symm
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨fun i => ⟨0, hb i⟩⟩
  let move (i : I) (a c : Fin (b i)) : X ≃ X :=
    Equiv.piCongrRight (Function.update (fun j => Equiv.refl (Fin (b j))) i (Equiv.swap a c))
  have same (i : I) (a c : Fin (b i)) (x : X) :
      x i = a ↔ move i a c x i = c := by
    change x i = a ↔
      Function.update (fun j => Equiv.refl (Fin (b j))) i (Equiv.swap a c) i (x i) = c
    rw [Function.update_self]
    exact (Equiv.swap a c).apply_eq_iff_eq.symm.trans
      (iff_of_eq (congrArg (fun z => Equiv.swap a c (x i) = z) (Equiv.swap_apply_left a c)))
  have other (i j : I) (h : j ≠ i) (a c : Fin (b i)) (x : X) :
      move i a c x j = x j := by
    change Function.update (fun l => Equiv.refl (Fin (b l))) i (Equiv.swap a c) j (x j) = x j
    rw [Function.update_of_ne h]
    rfl
  refine ⟨n, hn, v, ?_, ?_⟩
  · intro i a
    have h := uniformFiber v (fun x => x i) a (fun c => ⟨move i a c, same i a c⟩)
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  · intro i j hij a c
    have h := uniformFiber v (fun x => (x i, x j)) (a, c) (by
      rintro ⟨r, s⟩
      refine ⟨(move i a r).trans (move j c s), ?_⟩
      intro x
      simp only [Prod.mk.injEq, Equiv.trans_apply, other j i hij,
        ← same j c s, other i j hij.symm, ← same i a r])
    simp only [Fintype.card_prod, Fintype.card_fin, Prod.mk.injEq, ← Nat.mul_assoc] at h
    exact_mod_cast h

end Voting
