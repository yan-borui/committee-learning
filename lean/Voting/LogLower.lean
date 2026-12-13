import Voting.Arrange
import Voting.Blocks
import Voting.Product
import Voting.PoolIncidence
import Voting.PoolUtility
import Voting.PoolLottery

/-! A logarithmic penalty for single-winner second moments, witnessed by an
explicit sequence of electorate sizes and a fixed report per size and t. -/
open Finset
noncomputable section
namespace Voting

private lemma pool_scales {d M m : ℕ} (hM : M = d * 2^(4*d))
    (hlo : d^2 * 2^(6*d) ≤ m) (hhi : m ≤ d^2 * 2^(7*d)) :
    d*M ≤ m ∧ m*2^d ≤ M^2 ∧ (d*M) * M^2 ≤ m^2 := by
  rw [hM]
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ hlo
    rw [← mul_assoc, ← sq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · apply le_trans (Nat.mul_le_mul_right _ hhi)
    rw [mul_assoc, ← pow_add, mul_pow, ← pow_mul, show 7*d+d = 4*d*2 by omega]
  · apply le_trans _ (Nat.pow_le_pow_left hlo 2)
    apply le_of_eq
    symm
    rw [mul_pow, ← pow_mul (2:ℕ) (6*d) 2, mul_pow d, ← pow_mul (2:ℕ) (4*d) 2]
    rw [show 6*d*2 = 4*d+4*d*2 by omega, pow_add]
    ring

/-- The same dyadic pools work for every candidate count in this interval.
Extra candidates are placed at the bottom of each ranking. -/
theorem logLowerInterval {d M m t : ℕ} (hd : 0 < d) (hM : M = d * 2^(4*d))
    (hlo : d^2 * 2^(6*d) ≤ m) (hhi : m ≤ d^2 * 2^(7*d))
    (_ht : 0 < t) (htm : t ≤ m) :
    Lower m 1 t 2 (((d:ℝ) * M) / 17) := by
  classical
  have hM₀ : 0 < M := by rw [hM]; positivity
  have hm₀ : 0 < m := lt_of_lt_of_le (by positivity) hlo
  obtain ⟨hsize, hscale, hid⟩ := pool_scales hM hlo hhi
  obtain ⟨I, instI, rank, b, hb, hsum, hwidth, hrank, hprefix, ⟨e⟩⟩ :=
    blocks d M m hd hM hsize
  let _ : Fintype I := instI
  have hcard : Fintype.card (Σ i, Fin (b i)) = d*M := by
    simp only [Fintype.card_sigma, Fintype.card_fin, hsum]
  have _ : Nonempty (Σ i, Fin (b i)) := Fintype.card_pos_iff.mp (by rw [hcard]; positivity)
  obtain ⟨n,hn,v,h₁,h₂⟩ := independent b hb
  obtain ⟨σ, hσ⟩ := arrange htm rank (fun h j => e ⟨j, v h j⟩)
  intro f
  let L := f n hn σ
  obtain ⟨⟨i,x⟩,hp⟩ := Pool.rare e L
  rw [hcard] at hp
  let a := e ⟨i,x⟩
  let P := Pool.poolPrefix e rank v i x
  have hP (h : Fin n) : (P h).card ≤ 2 * 2^(rank i) := by
    unfold P Pool.poolPrefix
    split
    · exact card_image_le.trans (hprefix i)
    · simp
  have htop (h : Fin n) (r : Fin t) (c : Fin m)
      (hy : ∀ j : Fin t, j < r → σ h j ≠ c) (hc : c ∈ P h) : σ h r ∈ P h := by
    obtain ⟨hv,hc'⟩ := (Pool.mem_prefix e rank v i x h c).mp hc
    exact (Pool.mem_prefix e rank v i x h _).mpr ⟨hv, hσ h r c hy (rank i) hc'⟩
  have ha : ((univ.filter fun h => a ∈ P h).card : ℝ) * b i = n := by
    unfold a P
    rw [Pool.frequency]
    exact h₁ i x
  have hmi : m * 2^rank i ≤ M^2 :=
    (Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide : 0 < 2) (hrank i).le)).trans hscale
  obtain ⟨u,hu,hbest,hother⟩ := Pool.witness hm₀ (by positivity) (hb i) (hwidth i)
    σ a P hP htop ha (Pool.other_frequency e rank v i x hwidth hmi h₂)
  refine ⟨n,hn,σ,u,Pool.single a,hu,?_,?_⟩
  · rw [Pool.single_welfare]
    exact lt_of_lt_of_le (by positivity) hbest
  · rw [← Nat.cast_mul]
    exact Pool.combine L hm₀ hM₀ hid u hu a hp hbest hother

/-- For m = d² 2^(6d) and M = d 2^(4d), distortion is at least d M / 17.
Since (d M)^3 = (m d)^2 and log m is of order d, no uniform O(m^(2/3))
guarantee is possible even when the entire ranking is reported. -/
theorem logLower {d M m t : ℕ} (hd : 0 < d) (hM : M = d * 2^(4*d))
    (hm : m = d^2 * 2^(6*d)) (ht : 0 < t) (htm : t ≤ m) :
    Lower m 1 t 2 (((d:ℝ) * M) / 17) := by
  refine logLowerInterval hd hM hm.ge ?_ ht htm
  rw [hm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

end Voting
