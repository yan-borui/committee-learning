import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators

/-! The population loss identity for a prediction made before the next draw. -/
open Finset
namespace Voting

/-- Sum over all equally likely streams of independent voter draws, fixing the
predictor's coins. The prediction may include any event determined by the past,
so the loss may also be restricted to that event. -/
theorem freshLoss {n N : ℕ} (hn : 0 < n) (j : Fin N) {B : Type}
    (T : (Fin N → Fin n) → B)
    (hpast : ∀ v w, (∀ l, l < j → v l = w l) → T v = T w)
    (loss : B → Fin n → ℝ) :
    (∑ v, loss (T v) (v j)) = ∑ v, (∑ i, loss (T v) i) / (n : ℝ) := by
  have hT (v : Fin N → Fin n) (i : Fin n) : T (Function.update v j i) = T v :=
    hpast _ _ fun l hl => Function.update_of_ne (ne_of_lt hl) _ _
  let exchange (x : (Fin N → Fin n) × Fin n) := (Function.update x.1 j x.2, x.1 j)
  have hinv : Function.Involutive exchange := by
    rintro ⟨v, i⟩
    simp only [exchange, Function.update_idem, Function.update_eq_self, Function.update_self]
  let e : Equiv.Perm ((Fin N → Fin n) × Fin n) := ⟨exchange, exchange, hinv, hinv⟩
  have h := Equiv.sum_comp e (fun x => loss (T x.1) x.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  change (∑ v, ∑ i, loss (T (Function.update v j i)) (v j)) = _ at h
  simp only [hT, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at h
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← sum_div, eq_div_iff hn'.ne', mul_comm]
  exact h

end Voting
