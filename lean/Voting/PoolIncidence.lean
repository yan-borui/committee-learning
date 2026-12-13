import Voting.Defs
import Mathlib.Tactic.Linarith

/-! Each named candidate belongs to one slot. A different candidate can
share the marked prefix only when a second independent coordinate hits. -/
open Finset
noncomputable section
namespace Voting.Pool

variable {I : Type} [Fintype I] {b : I → ℕ} {m n M : ℕ}

def poolPrefix (e : (Σ i, Fin (b i)) ↪ Fin m) (rank : I → ℕ)
    (v : Fin n → (i : I) → Fin (b i)) (i : I) (x : Fin (b i)) (h : Fin n) :
    Finset (Fin m) :=
  if v h i = x then
    (univ.filter fun j => rank j ≤ rank i).image (fun j => e ⟨j, v h j⟩)
  else ∅

lemma mem_prefix (e : (Σ i, Fin (b i)) ↪ Fin m) (rank : I → ℕ)
    (v : Fin n → (i : I) → Fin (b i)) (i : I) (x : Fin (b i)) (h : Fin n) (a : Fin m) :
    a ∈ poolPrefix e rank v i x h ↔
      v h i = x ∧ ∃ j, rank j ≤ rank i ∧ e ⟨j, v h j⟩ = a := by
  by_cases he : v h i = x <;> simp [poolPrefix, he]

lemma frequency (e : (Σ i, Fin (b i)) ↪ Fin m) (rank : I → ℕ)
    (v : Fin n → (i : I) → Fin (b i)) (i : I) (x : Fin (b i)) :
    (univ.filter fun h => e ⟨i,x⟩ ∈ poolPrefix e rank v i x h) =
    (univ.filter fun h => v h i = x) := by
  ext h
  rw [mem_filter, mem_filter, mem_prefix]
  constructor
  · exact fun h' => ⟨h'.1,h'.2.1⟩
  · rintro ⟨h₀,hx⟩
    exact ⟨h₀,hx,i,le_rfl,by rw [hx]⟩

omit [Fintype I] in
private lemma cardinal_bound (rank : I → ℕ) (he : ∀ i, 2^(rank i) * b i = M)
    (i j : I) (hle : rank j ≤ rank i) (h : m * 2^(rank i) ≤ M^2) :
    m ≤ b i * b j * 2^(rank i) := by
  have hc : M ≤ 2^(rank i) * b j := by
    calc
      M = 2^(rank j) * b j := (he j).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hle)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := rank i))
  calc
    _ ≤ M^2 := h
    _ = M * M := sq _
    _ ≤ (2^rank i * b i) * (2^rank i * b j) :=
      Nat.mul_le_mul (he i).ge hc
    _ = _ := by ring

theorem other_frequency (e : (Σ i, Fin (b i)) ↪ Fin m) (rank : I → ℕ)
    (v : Fin n → (i : I) → Fin (b i)) (i : I) (x : Fin (b i))
    (he : ∀ i, 2^(rank i) * b i = M) (h : m * 2^(rank i) ≤ M^2)
    (h₂ : ∀ (i j : I) (_ : i ≠ j) (a : Fin (b i)) (c : Fin (b j)),
      ((univ.filter fun h => v h i = a ∧ v h j = c).card:ℝ) * b i * b j = n)
    (c : Fin m) (hc : c ≠ e ⟨i,x⟩) :
    ((univ.filter fun h => c ∈ poolPrefix e rank v i x h).card:ℝ) * m ≤
      (n:ℝ) * ((2^(rank i):ℕ):ℝ) := by
  let A := univ.filter (fun h => c ∈ poolPrefix e rank v i x h)
  by_cases hex : A.Nonempty
  · obtain ⟨h₀, hh₀⟩ := hex
    obtain ⟨hi, j, hj, hjc⟩ := (mem_prefix _ _ _ _ _ _ _).mp (mem_filter.mp hh₀).2
    have hij : i ≠ j := by
      intro heq
      subst j
      rw [hi] at hjc
      exact hc hjc.symm
    let B := univ.filter (fun h => v h i = x ∧ v h j = v h₀ j)
    have hs : A ⊆ B := by
      intro l hl
      obtain ⟨hx, j', _, heq⟩ := (mem_prefix _ _ _ _ _ _ _).mp (mem_filter.mp hl).2
      have hsig := e.injective (heq.trans hjc.symm)
      have hj' : j' = j := congrArg Sigma.fst hsig
      subst j'
      exact mem_filter.mpr ⟨mem_univ _, hx, by simpa using hsig⟩
    have hle := cardinal_bound rank he i j hj h
    calc
      _ ≤ (B.card : ℝ) * ((b i:ℝ) * b j * ((2^(rank i):ℕ):ℝ)) := by
        apply mul_le_mul _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        · exact Nat.cast_le.mpr (card_le_card hs)
        · exact_mod_cast hle
      _ = (B.card : ℝ) * b i * b j * ((2^(rank i):ℕ):ℝ) := by ring
      _ = _ := congrArg (fun z : ℝ => z * ((2^(rank i):ℕ):ℝ)) (h₂ i j hij x (v h₀ j))
  · change (A.card:ℝ) * m ≤ _
    rw [not_nonempty_iff_eq_empty.mp hex, card_empty, Nat.cast_zero, zero_mul]
    positivity

end Voting.Pool
