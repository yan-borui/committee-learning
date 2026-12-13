import Voting.Defs
import Voting.Game
import Voting.Response

open Finset
noncomputable section
namespace Voting

private lemma weighted {n : ℕ} (d v : Fin n → ℝ) (e : ℝ)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (h : ∀ I : Finset (Fin n), ∑ i ∈ I, d i ≤ e) :
    ∑ i, v i * d i ≤ e := by
  apply le_trans _ (h (univ.filter (fun i => 0 ≤ d i)))
  rw [sum_filter]
  refine sum_le_sum fun i _ => ?_
  split
  · next h => exact mul_le_of_le_one_left h (hv i).2
  · next h => exact mul_nonpos_of_nonneg_of_nonpos (hv i).1 (le_of_not_ge h)

theorem dominance {m k n : ℕ} (hn : 0 < n) (hkm : k ≤ m)
    (score : Fin n → Committee m k → ℕ) (L : ℝ) (hL : 0 < L) :
    ∃ μ : Lottery m k, ∀ (Y : Committee m k) (v : Fin n → ℝ),
      (∀ i, 0 ≤ v i ∧ v i ≤ 1) →
      ∑ i, v i ≤ L * (∑ i, v i *
        ∑ S, μ.mass S * (if score i Y ≤ score i S then (1 : ℝ) else 0)) + 2 * ((n:ℝ) / L) := by
  obtain ⟨Z,_,hZ⟩ := exists_superset_card_eq (show (∅ : Finset (Fin m)).card ≤ k from Nat.zero_le k)
    (by simpa using hkm)
  let _ : Nonempty (Committee m k) := ⟨⟨Z,hZ⟩⟩
  let f (a : Committee m k × Finset (Fin n)) (b : Committee m k) :=
    (a.2.card : ℝ) - L * ∑ i ∈ a.2, (if score i a.1 ≤ score i b then (1:ℝ) else 0)
  obtain ⟨p,hp,h1,hg⟩ := game f ((n:ℝ)/L) (div_pos (by exact_mod_cast hn) hL)
    (response score L hL)
  refine ⟨⟨p,hp,h1⟩, ?_⟩
  intro Y v hv
  let H (i : Fin n) (S : Committee m k) := if score i Y ≤ score i S then (1:ℝ) else 0
  let d (i : Fin n) := 1 - L * ∑ S, p S * H i S
  have h (I : Finset (Fin n)) : ∑ i ∈ I, d i ≤ 2 * ((n:ℝ)/L) := by
    refine le_trans (le_of_eq ?_) (hg (Y,I))
    change (∑ i ∈ I, (1 - L * ∑ S, p S * H i S)) =
      ∑ S, p S * ((I.card : ℝ) - L * ∑ i ∈ I, H i S)
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sub, ← sum_mul,
      h1, one_mul, ← mul_sum]
    rw [sum_comm (s := I)]
    simp_rw [← mul_sum, mul_left_comm (p _ ) L, ← mul_sum]
  have hw := weighted d v _ hv h
  unfold d at hw
  simp only [mul_sub, mul_one, sum_sub_distrib, mul_left_comm (v _) L, ← mul_sum] at hw
  exact sub_le_iff_le_add'.mp hw

end Voting
