import Voting.Defs
import Voting.Light
import Mathlib.Data.Fintype.Prod

/-! A first-moment lower bound from disjoint top-t reports and a common hidden name. -/
open Finset
noncomputable section
namespace Voting

variable {m k t n : ℕ}

private def selected (a : Fin m) (S : Committee m k) : ℝ :=
  if a ∈ S.val then 1 else 0

private lemma least_mass (hm : 0 < m) (μ : Lottery m k) :
    ∃ a, (m : ℝ) * ∑ S, μ.mass S * selected a S ≤ k := by
  let w (a : Fin m) := ∑ S, μ.mass S * selected a S
  have hw : ∑ a, w a = k := by
    have hrow (S : Committee m k) : ∑ a, selected a S = k := by
      simp [selected, S.property]
    unfold w
    rw [sum_comm]
    simp_rw [← mul_sum, hrow, ← sum_mul, μ.total, one_mul]
  obtain ⟨A, _, hA, h⟩ := light (univ : Finset (Fin m)) 1 (by simp; omega) w
  obtain ⟨a, rfl⟩ := card_eq_one.mp hA
  exact ⟨a, by simpa only [sum_singleton, hw, card_univ, Fintype.card_fin,
    Nat.cast_one, one_mul] using h⟩

private def names (σ : Profile m t n) (i : Fin n) := univ.map (σ i)

private def covers (σ : Profile m t n) (S : Committee m k) (i : Fin n) : Prop :=
  ∃ b ∈ S.val, b ∈ names σ i

private instance coversDec (σ : Profile m t n) (S : Committee m k) (i : Fin n) :
    Decidable (covers σ S i) := by unfold covers; infer_instance

/-- Each covered voter can be assigned a distinct committee member. -/
private lemma covered_bound (σ : Profile m t n)
    (hσ : ∀ i j b, b ∈ names σ i → b ∈ names σ j → i = j) (S : Committee m k) :
    ∑ i, (if covers σ S i then (1 : ℝ) else 0) ≤ k := by
  let C := univ.filter (covers σ S)
  have he (i : ↥C) : ∃ b ∈ S.val, b ∈ names σ i.val := (mem_filter.mp i.property).2
  choose b hb hb' using he
  let f : ↥C → ↥S.val := fun i => ⟨b i, hb i⟩
  have hf : Function.Injective f := by
    intro i j h
    have h' : b i = b j := congrArg Subtype.val h
    exact Subtype.ext (hσ _ _ _ (hb' i) (h'.symm ▸ hb' j))
  have hc : C.card ≤ k := by
    simpa only [Fintype.card_coe, S.property] using Fintype.card_le_of_injective f hf
  rw [sum_boole]
  exact Nat.cast_le.mpr hc

private def pool (σ : Profile m t n) (a : Fin m) (i : Fin n) :=
  insert a (names σ i)

private def tied (σ : Profile m t n) (a : Fin m) : Utility m n :=
  fun i b => if b ∈ pool σ a i then ((pool σ a i).card : ℝ)⁻¹ else 0

private lemma pool_pos (σ : Profile m t n) (a : Fin m) (i : Fin n) :
    0 < ((pool σ a i).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr (insert_nonempty _ _))

private lemma tied_valid (σ : Profile m t n) (a : Fin m) : Valid σ (tied σ a) := by
  constructor
  · intro i b
    unfold tied
    split
    · exact inv_nonneg.mpr (pool_pos σ a i).le
    · exact le_rfl
  · intro i
    unfold tied
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ (pool_pos σ a i).ne']
  · intro i r b _
    have h : σ i r ∈ pool σ a i :=
      mem_insert_of_mem (mem_map.mpr ⟨r, mem_univ _, rfl⟩)
    unfold tied
    rw [ite_eq_left h]
    split
    · exact le_rfl
    · exact inv_nonneg.mpr (pool_pos σ a i).le

private lemma benchmark (ht : 0 < t) (σ : Profile m t n)
    (a : Fin m) (Y : Committee m k) (ha : a ∈ Y.val) :
    (n : ℝ) ≤ 2 * (t : ℝ) * welfare (tied σ a) Y := by
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  unfold welfare
  rw [mul_sum]
  calc
    _ = ∑ _i : Fin n, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      have hc : (pool σ a i).card ≤ 2 * t := by
        have hc' : (names σ i).card = t := by simp [names]
        exact (card_insert_le a (names σ i)).trans (by omega)
      have hv : ((pool σ a i).card : ℝ)⁻¹ ≤ value (tied σ a i) Y.val := by
        unfold value
        rw [dite_eq_left (show Y.val.Nonempty from ⟨a, ha⟩)]
        exact (show ((pool σ a i).card : ℝ)⁻¹ ≤ tied σ a i a by
          simp [tied, pool]).trans (le_sup' (tied σ a i) ha)
      calc
        _ = ((pool σ a i).card : ℝ) * ((pool σ a i).card : ℝ)⁻¹ :=
          (mul_inv_cancel₀ (pool_pos σ a i).ne').symm
        _ ≤ _ := mul_le_mul (by exact_mod_cast hc) hv
          (inv_nonneg.mpr (pool_pos σ a i).le) (mul_nonneg (by norm_num) ht'.le)

private lemma tied_bound (hk : 0 < k) (σ : Profile m t n)
    (hσ : ∀ i j b, b ∈ names σ i → b ∈ names σ j → i = j)
    (a : Fin m) (S : Committee m k) :
    (t : ℝ) * welfare (tied σ a) S ≤ k + (n : ℝ) * selected a S := by
  have hs : S.val.Nonempty := card_pos.mp (by rw [S.property]; exact hk)
  unfold welfare
  rw [mul_sum]
  calc
    _ ≤ ∑ i, ((if covers σ S i then (1 : ℝ) else 0) + selected a S) := by
      apply sum_le_sum
      intro i _
      have h1 : 0 ≤ (if covers σ S i then (1 : ℝ) else 0) := by split <;> simp
      have h2 : 0 ≤ selected a S := by unfold selected; split <;> simp
      obtain ⟨b, hb, he⟩ := exists_mem_eq_sup' hs (tied σ a i)
      unfold value
      rw [dite_eq_left hs, he]
      unfold tied
      split
      next h =>
        have hc : t ≤ (pool σ a i).card := by
          simpa only [pool, names, card_map, card_univ, Fintype.card_fin] using
            card_le_card (subset_insert a (names σ i))
        have hu : (t : ℝ) * ((pool σ a i).card : ℝ)⁻¹ ≤ 1 := by
          rw [mul_inv_le_iff₀ (pool_pos σ a i), one_mul]
          exact Nat.cast_le.mpr hc
        apply hu.trans
        rcases mem_insert.mp h with rfl | h
        · simpa [selected, hb] using add_le_add_left h1 (1 : ℝ)
        · rw [ite_eq_left (show covers σ S i from ⟨b, hb, h⟩)]
          exact le_add_of_nonneg_right h2
      next =>
        rw [mul_zero]
        exact add_nonneg h1 h2
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact add_le_add_left (covered_bound σ hσ S) _

private lemma tied_mean (hk : 0 < k) (hn : n ≤ m) (σ : Profile m t n)
    (hσ : ∀ i j b, b ∈ names σ i → b ∈ names σ j → i = j)
    (μ : Lottery m k) (a : Fin m) (ha : (m : ℝ) * ∑ S, μ.mass S * selected a S ≤ k) :
    (t : ℝ) * moment 1 (tied σ a) μ ≤ 2 * k := by
  have hq : 0 ≤ ∑ S, μ.mass S * selected a S := by
    apply sum_nonneg
    intro S _
    exact mul_nonneg (μ.nonneg S) (by unfold selected; split <;> simp)
  have hn' := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hq).trans ha
  unfold moment
  simp_rw [Real.rpow_one]
  rw [mul_sum]
  calc
    _ ≤ ∑ S, μ.mass S * (k + (n : ℝ) * selected a S) := by
      apply sum_le_sum
      intro S _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (tied_bound hk σ hσ a S) (μ.nonneg S)
    _ = k + (n : ℝ) * ∑ S, μ.mass S * selected a S := by
      simp_rw [mul_add, mul_left_comm (μ.mass _) (n : ℝ)]
      rw [sum_add_distrib, ← sum_mul, μ.total, one_mul, ← mul_sum]
    _ ≤ _ := by linarith only [hn']

/-- With disjoint reports, adding a low-marginal name to every voter's utility
support costs little in expectation but gives a common representative. -/
theorem tailLower {m k t : ℕ} (hk : 0 < k) (hkm : k ≤ m) (ht : 0 < t) (htm : t ≤ m) :
    Lower m k t 1 (((m : ℝ) / ((k : ℝ) * t)) / 8) := by
  intro f
  let n := m / t
  have hn : 0 < n := Nat.div_pos htm ht
  have hnle : n ≤ m := Nat.div_le_self _ _
  have hnt : n * t ≤ m := Nat.div_mul_le_self _ _
  have hm : m ≤ 2 * (n * t) := by
    have hd : m % t + n * t = m := by rw [mul_comm n]; exact Nat.mod_add_div _ _
    have hl : t ≤ n * t := by simpa using Nat.mul_le_mul_right t hn
    have hr := Nat.mod_lt m ht
    omega
  obtain ⟨e⟩ : Nonempty ((Fin n × Fin t) ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hnt)
  let σ : Profile m t n := fun i =>
    ⟨fun j => e (i, j), fun _ _ h => (Prod.mk.inj (e.injective h)).2⟩
  have hσ : ∀ i j b, b ∈ names σ i → b ∈ names σ j → i = j := by
    intro i j b hi hj
    obtain ⟨u, _, hu⟩ := mem_map.mp hi
    obtain ⟨v, _, hv⟩ := mem_map.mp hj
    exact (Prod.mk.inj (e.injective (show e (i, u) = e (j, v) from hu.trans hv.symm))).1
  obtain ⟨a, ha⟩ := least_mass (hk.trans_le hkm) (f n hn σ)
  obtain ⟨s, hs, hc⟩ := exists_superset_card_eq
    (s := ({a} : Finset (Fin m))) (n := k) (by simp; omega) (by simpa using hkm)
  let Y : Committee m k := ⟨s, hc⟩
  have hy := benchmark ht σ a Y (hs (mem_singleton_self _))
  have he := tied_mean hk hnle σ hσ (f n hn σ) a ha
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨n, hn, σ, tied σ a, Y, tied_valid σ a, ?_, ?_⟩
  · exact pos_of_mul_pos_right (hn'.trans_le hy) (mul_nonneg (by norm_num) ht'.le)
  · let D := ((m : ℝ) / ((k : ℝ) * t)) / 8
    have hD : 0 ≤ D := div_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hk' ht').le)
      (by norm_num)
    have hDk : D * (2 * (k : ℝ)) ≤ (n : ℝ) / 2 := by
      unfold D
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by norm_num),
        div_mul_eq_mul_div, div_le_iff₀ (mul_pos hk' ht')]
      have hmr : (m : ℝ) ≤ 2 * ((n : ℝ) * t) := by exact_mod_cast hm
      linarith only [mul_le_mul_of_nonneg_right hmr hk'.le]
    rw [Real.rpow_one]
    apply le_of_mul_le_mul_left _ ht'
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left he hD).trans (hDk.trans (by linarith only [hy]))

end Voting
