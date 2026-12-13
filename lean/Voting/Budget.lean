import Voting.Replay
import Voting.Harmonic

/-! A larger sampling budget can be used to draw one uniform voter.
The rule sees the sampled reports only. -/

open Finset
noncomputable section
namespace Voting

variable {m k n t s : ℕ}

private def oneIndex (n : ℕ) : Fin n ≃ (Fin 1 → Fin n) where
  toFun i _ := i
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by ext j; rw [Subsingleton.elim j (0 : Fin 1)]

private def mix {A : Type} [Fintype A] (q : A → ℝ)
    (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1) (g : A → Lottery m k) : Lottery m k where
  mass S := ∑ i, q i * (g i).mass S
  nonneg S := sum_nonneg fun i _ => mul_nonneg (hq i) ((g i).nonneg S)
  total := by
    rw [sum_comm]
    simp only [← mul_sum, Lottery.total, mul_one, h1]

private lemma mix_moment {A : Type} [Fintype A] (q : A → ℝ)
    (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1) (g : A → Lottery m k) (p : ℝ)
    (u : Utility m n) :
    moment p u (mix q hq h1 g) = ∑ i, q i * moment p u (g i) := by
  simp only [moment, mix, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- A one-report rule can be run from any positive budget without changing
the welfare moment, for every profile, utility matrix and order. -/
theorem oneFromSample (hs : 0 < s) (g : (Fin t ↪ Fin m) → Lottery m k) :
    ∃ f : SampleRule m k t s, ∀ (n : ℕ) (hn : 0 < n) (σ : Profile m t n)
      (u : Utility m n) (p : ℝ),
      observed f hn σ u p = observed (oneSample g) hn σ u p := by
  classical
  have law (n : ℕ) (hn : 0 < n) := sampleReplay (s := s) (r := 1) hn hs
  let q (n : ℕ) (hn : 0 < n) := (law n hn).choose
  have facts (n : ℕ) (hn : 0 < n) := (law n hn).choose_spec
  let sel (n : ℕ) (hn : 0 < n) (I : Committee n (min s n)) (v : Fin 1 → Fin n) : ↥I.val :=
    if h : v 0 ∈ I.val then ⟨v 0, h⟩ else
      let hI : I.val.Nonempty := card_pos.mp (by rw [I.property]; exact lt_min hs hn)
      ⟨hI.choose, hI.choose_spec⟩
  let f : SampleRule m k t s := fun n hn I reports =>
    mix (q n hn I) ((facts n hn).1 I) ((facts n hn).2.1 I)
      (fun v => g (reports (sel n hn I v)))
  refine ⟨f, ?_⟩
  intro n hn σ u p
  rw [observed_one, observed]
  let M (i : Fin n) := moment p u (g (σ i))
  let C := (Fintype.card (Committee n (min s n)) : ℝ)
  have hterm (I : Committee n (min s n)) (v : Fin 1 → Fin n) :
      q n hn I v * M (sel n hn I v).val = q n hn I v * M (v 0) := by
    by_cases h : v 0 ∈ I.val
    · simp only [sel, dite_eq_left h]
    · have hz : q n hn I v = 0 := (facts n hn).2.2.1 I v 0 h
      rw [hz, zero_mul, zero_mul]
  have hI (I : Committee n (min s n)) :
      moment p u (f n hn I (fun i => σ i.val)) =
        ∑ v : Fin 1 → Fin n, q n hn I v * M (v 0) := by
    unfold f
    rw [mix_moment]
    exact sum_congr rfl fun v _ => hterm I v
  simp_rw [hI]
  rw [sum_comm, sum_div]
  have hcard := (Fintype.card_congr (oneIndex n)).symm.trans (Fintype.card_fin n)
  calc
    _ = ∑ v : Fin 1 → Fin n, M (v 0) / (n : ℝ) := by
      apply sum_congr rfl
      intro v _
      have hv : (∑ I, q n hn I v) / C = 1 / (Fintype.card (Fin 1 → Fin n) : ℝ) :=
        (facts n hn).2.2.2 v
      rw [hcard] at hv
      rw [← sum_mul, ← div_mul_eq_mul_div, hv, div_mul_eq_mul_div, one_mul]
    _ = _ := by
      rw [← Equiv.sum_comp (oneIndex n) (fun v => M (v 0) / (n : ℝ)), ← sum_div]
      rfl

theorem harmonicSampleUpper (hm : 0 < m) (hs : 0 < s) (p : ℝ) (hp : 1 ≤ p) :
    SampleUpper m 1 m s p (2 * ((m : ℝ) * harmonicSum m) ^ (p / (p + 1))) := by
  obtain ⟨f, hf⟩ := oneFromSample hs (ballotLottery hm)
  refine ⟨f, ?_⟩
  intro n hn σ u hu Y
  rw [hf]
  exact oneBallotGuarantee hm p hp hn hu Y

end Voting
