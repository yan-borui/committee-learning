import Voting.Defs

open Finset
noncomputable section
namespace Voting
variable {m k t n : ℕ} {σ : Profile m t n} {u : Utility m n}

def included (σ : Profile m t n) (i : Fin n) (Y : Committee m k) : Prop :=
  ∃ r, σ i r ∈ Y.val

def rankScore (σ : Profile m t n) (i : Fin n) (Y : Committee m k) : ℕ :=
  (univ.filter fun r => σ i r ∈ Y.val).sup fun r => t - r.val

lemma mem_le_value {v : Fin m → ℝ} {S : Finset (Fin m)} {a : Fin m}
    (ha : a ∈ S) : v a ≤ value v S := by
  rw [value, dite_eq_left (show S.Nonempty from ⟨a, ha⟩)]
  exact Finset.le_sup' v ha

lemma value_le {v : Fin m → ℝ} {S : Finset (Fin m)} {x : ℝ}
    (hx : 0 ≤ x) (h : ∀ a ∈ S, v a ≤ x) : value v S ≤ x := by
  rw [value]
  split
  · exact Finset.sup'_le _ _ h
  · exact hx

lemma val_nonneg (hu : Valid σ u) (i : Fin n) (Y : Committee m k) :
    0 ≤ value (u i) Y.val := by
  by_cases h : Y.val.Nonempty
  · obtain ⟨a, ha⟩ := h
    exact (hu.nonneg i a).trans (mem_le_value ha)
  · simp [value, h]

lemma val_unit (hu : Valid σ u) (i : Fin n) (Y : Committee m k) :
    value (u i) Y.val ≤ 1 := by
  apply value_le zero_le_one
  intro a _
  exact (single_le_sum (fun b _ => hu.nonneg i b) (mem_univ a)).trans (hu.unit i).le

private lemma outrank (hu : Valid σ u) (i : Fin n) (Y S : Committee m k)
    (h : rankScore σ i Y ≤ rankScore σ i S)
    (r : Fin t) (hr : σ i r ∈ Y.val) : u i (σ i r) ≤ value (u i) S.val := by
  have h₀ : t - r.val ≤ rankScore σ i Y :=
    Finset.le_sup (f := fun j : Fin t => t - j.val) (mem_filter.mpr ⟨mem_univ _, hr⟩)
  have hp : (⊥ : ℕ) < t - r.val := Nat.sub_pos_of_lt r.isLt
  have hv := h₀.trans h
  unfold rankScore at hv
  obtain ⟨j, hj, hle⟩ := (Finset.le_sup_iff hp).mp hv
  have hji : j ≤ r := by change j.val ≤ r.val; omega
  have htop := hu.top i j (σ i r) (fun l hl he =>
    (ne_of_lt (lt_of_lt_of_le hl hji)) ((σ i).injective he))
  exact htop.trans (mem_le_value (mem_filter.mp hj).2)

theorem ordinal (hu : Valid σ u) (i : Fin n) (Y S : Committee m k)
    (hy : included σ i Y) (h : rankScore σ i Y ≤ rankScore σ i S) :
    value (u i) Y.val ≤ value (u i) S.val := by
  refine value_le (val_nonneg hu i S) ?_
  intro a ha
  by_cases he : ∃ r, σ i r = a
  · obtain ⟨r, rfl⟩ := he
    exact outrank hu i Y S h r ha
  · obtain ⟨r, hr⟩ := hy
    exact (hu.top i r a (fun j _ hj => he ⟨j,hj⟩)).trans (outrank hu i Y S h r hr)

theorem unlisted (hu : Valid σ u) (i : Fin n) (Y : Committee m k)
    (hy : ¬ included σ i Y) :
    ∀ a ∈ univ.image (σ i), value (u i) Y.val ≤ u i a := by
  intro a ha
  obtain ⟨r, _, rfl⟩ := mem_image.mp ha
  refine value_le (hu.nonneg i _) ?_
  intro b hb
  exact hu.top i r b fun j _ hj => hy ⟨j, hj.symm ▸ hb⟩

/-- Both directions of the comparison between rank constraints and weak sorting. -/
theorem top_iff (σ : Profile m t n) (u : Utility m n) :
    (∀ i (r : Fin t) a, (∀ j : Fin t, j < r → σ i j ≠ a) → u i a ≤ u i (σ i r)) ↔
    (∀ i (r j : Fin t), r ≤ j → u i (σ i j) ≤ u i (σ i r)) ∧
    (∀ i (r : Fin t) a, a ∉ Set.range (σ i) → u i a ≤ u i (σ i r)) := by
  constructor
  · intro h
    exact ⟨fun i r j hr => h i r _ (fun l hl he =>
      (ne_of_lt (lt_of_lt_of_le hl hr)) ((σ i).injective he)),
      fun i r a ha => h i r a (fun j _ hj => ha ⟨j,hj⟩)⟩
  · rintro ⟨h₁,h₂⟩ i r a h
    by_cases ha : a ∈ Set.range (σ i)
    · obtain ⟨j,rfl⟩ := ha
      exact h₁ i r j (le_of_not_gt fun hj => h j hj rfl)
    · exact h₂ i r a ha

end Voting
