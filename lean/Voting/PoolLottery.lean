import Voting.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Max

/-! A single underrepresented winner suffices for the second-moment bound. -/
open Finset
noncomputable section
namespace Voting.Pool

variable {m n : ℕ}

def single (a : Fin m) : Committee m 1 := ⟨{a}, card_singleton a⟩

lemma single_welfare (u : Utility m n) (a : Fin m) :
    welfare u (single a) = ∑ h, u h a := by
  simp [welfare, value, single]

lemma rare {A : Type} [Fintype A] [Nonempty A] (e : A ↪ Fin m) (L : Lottery m 1) :
    ∃ i, (Fintype.card A : ℝ) * L.mass (single (e i)) ≤ 1 := by
  classical
  let f : A → Committee m 1 := fun i => single (e i)
  have hf : Function.Injective f := by
    intro i j he
    apply e.injective
    simpa only [f, single, singleton_inj] using congrArg Subtype.val he
  obtain ⟨i, _, hi⟩ := (univ : Finset A).exists_min_image (fun j => L.mass (f j)) univ_nonempty
  refine ⟨i, ?_⟩
  calc
    _ = ∑ _ : A, L.mass (f i) := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ ∑ j, L.mass (f j) := sum_le_sum fun j hj => hi j hj
    _ = ∑ S ∈ univ.image f, L.mass S := (sum_image hf.injOn).symm
    _ ≤ ∑ S, L.mass S := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => L.nonneg S
    _ = 1 := L.total

private lemma outside (u : Utility m n) (a : Fin m) (z : ℝ)
    (h : ∀ c, c ≠ a → (∑ i, u i c) ≤ z)
    (S : Committee m 1) (hs : S ≠ single a) : welfare u S ≤ z := by
  obtain ⟨c, hc⟩ := card_eq_one.mp S.property
  have eq : S = single c := Subtype.ext hc
  rw [eq, single_welfare]
  exact h c (fun hh => hs (hh ▸ eq))

private lemma split_moment {t : ℕ} {σ : Profile m t n} (L : Lottery m 1)
    (u : Utility m n) (hu : Valid σ u) (a : Fin m) (z : ℝ)
    (h : ∀ c, c ≠ a → (∑ i, u i c) ≤ z) :
    moment 2 u L ≤ L.mass (single a) * welfare u (single a) ^ 2 + z ^ 2 := by
  let Y := single a
  have pos (S : Committee m 1) : 0 ≤ welfare u S := by
    obtain ⟨c, hc⟩ := card_eq_one.mp S.property
    rw [show S = single c from Subtype.ext hc, single_welfare]
    exact sum_nonneg fun i _ => hu.nonneg i c
  calc
    _ ≤ ∑ S, L.mass S * ((if S = Y then welfare u Y ^ 2 else 0) + z ^ 2) := by
      apply sum_le_sum
      intro S _
      apply mul_le_mul_of_nonneg_left _ (L.nonneg S)
      rw [Real.rpow_two]
      by_cases hs : S = Y
      · rw [hs, ite_eq_left rfl]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [ite_eq_right hs, zero_add]
        exact pow_le_pow_left₀ (pos S) (outside u a z h S hs) _
    _ = _ := by simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ,
      ite_true, ← sum_mul, L.total, one_mul, Y]

theorem combine {t N M : ℕ} {σ : Profile m t n} (L : Lottery m 1)
    (hm : 0 < m) (hM : 0 < M) (heq : N*M^2 ≤ m^2)
    (u : Utility m n) (hu : Valid σ u) (a : Fin m) (hp : N * L.mass (single a) ≤ 1)
    (ha : (n:ℝ) / (2 * M) ≤ ∑ i, u i a)
    (h : ∀ c, c ≠ a → (∑ i, u i c) ≤ 2 * n / (m:ℝ)) :
    ((N:ℝ) / 17) * moment 2 u L ≤ welfare u (single a) ^ (2:ℝ) := by
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  have hMr : 0 < (M:ℝ) := by exact_mod_cast hM
  have hid : N * (M:ℝ)^2 ≤ (m:ℝ)^2 := by exact_mod_cast heq
  let W := welfare u (single a)
  have hw : (n:ℝ)/(2*M) ≤ W := by simpa only [W, single_welfare] using ha
  have hs : (N:ℝ) * (2 * n / (m:ℝ))^2 ≤ 16 * W^2 := by
    calc
      _ ≤ 16 * ((n:ℝ)/(2*M))^2 := by
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right hid (sq_nonneg (n:ℝ))]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) (by norm_num)
  have he := mul_le_mul_of_nonneg_left (split_moment L u hu a _ h) (Nat.cast_nonneg N)
  have hw' := mul_le_mul_of_nonneg_right hp (sq_nonneg W)
  rw [Real.rpow_two]
  change _ ≤ W ^ 2
  change _ ≤ (N:ℝ) * (L.mass (single a) * W ^ 2 + _) at he
  linarith

end Voting.Pool
