import Voting.LogLower
import Mathlib.Data.Nat.Log

/-! Select a dyadic block size for every sufficiently large candidate count. -/
open Finset
noncomputable section
namespace Voting

private def grid (d : ℕ) := d^2 * 2^(6*d)

private lemma grid_interval {m : ℕ} (hm : 2^54 ≤ m) :
    ∃ d : ℕ, 8 ≤ d ∧ grid d ≤ m ∧ m ≤ d^2 * 2^(7*d) ∧
      m ≤ 256 * grid d ∧ Nat.log 2 m ≤ 9*d := by
  let A := (range (m+1)).filter fun j => grid j ≤ m
  have h8 : 8 ∈ A := by
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by exact hm⟩
  have hA : A.Nonempty := ⟨8, h8⟩
  let d := A.max' hA
  have hd : 8 ≤ d := le_max' A 8 h8
  have hlo : grid d ≤ m := (mem_filter.mp (max'_mem A hA)).2
  have hnext : m < grid (d+1) := by
    by_contra! he
    have hdm : d+1 ≤ m := by
      apply le_trans _ he
      unfold grid
      rw [sq]
      exact (Nat.le_mul_of_pos_right _ (by omega : 0 < d+1)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    have hx : d+1 ∈ A := mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩
    exact Nat.not_succ_le_self d (le_max' A _ hx)
  have hmul : m ≤ 256 * grid d := by
    calc
      _ ≤ grid (d+1) := hnext.le
      _ ≤ (2*d)^2 * 2^(6*(d+1)) := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by
        unfold grid
        rw [show 6*(d+1) = 6*d+6 by omega, pow_add]
        ring
  refine ⟨d,hd,hlo,hmul.trans ?_,hmul,?_⟩
  · calc
      _ = d^2 * 2^(6*d+8) := by unfold grid; rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · apply le_of_lt
    apply Nat.log_lt_of_lt_pow (by omega)
    calc
      _ < grid (d+1) := hnext
      _ ≤ (2^(d+1))^2 * 2^(6*(d+1)) := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (Nat.lt_pow_self (by decide)).le _)
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)

private lemma grid_rate {m d M : ℕ} (hM : M = d * 2^(4*d))
    (hmul : m ≤ 256 * grid d) (hlog : Nat.log 2 m ≤ 9*d) :
    ((m:ℝ) * Nat.log 2 m) ^ ((2:ℝ)/3) / 2975 ≤ (d:ℝ) * M / 17 := by
  have hpow : (m * Nat.log 2 m)^2 ≤ (175 * (d*M))^3 := by
    calc
      _ ≤ ((256 * grid d) * (9*d))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul hmul hlog) 2
      _ = 2304^2 * (grid d * d)^2 := by ring
      _ ≤ 175^3 * (grid d * d)^2 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by
        unfold grid
        rw [hM, Nat.mul_comm 6 d, pow_mul (2:ℕ) d 6, Nat.mul_comm 4 d, pow_mul (2:ℕ) d 4]
        ring
  have hcast : ((m:ℝ) * Nat.log 2 m)^2 ≤ (175 * ((d:ℝ)*M))^3 := by exact_mod_cast hpow
  have hroot : ((m:ℝ) * Nat.log 2 m) ^ ((2:ℝ)/3) ≤ 175 * ((d:ℝ)*M) := by
    rw [show (2:ℝ)/3 = ((2:ℕ):ℝ) * ((3:ℕ):ℝ)⁻¹ by norm_num,
      Real.rpow_natCast_mul (by positivity)]
    have hx := Real.rpow_le_rpow (sq_nonneg _) hcast
      (show (0:ℝ) ≤ ((3:ℕ):ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast (by positivity) (by decide : (3:ℕ) ≠ 0)] at hx
  linarith

/-- At every sufficiently large size, the raw second-moment distortion is
at least (m floor(log₂ m))^(2/3) / 2975 for every report depth. -/
theorem logLowerAll {m t : ℕ} (hm : 2^54 ≤ m) (ht : 0 < t) (htm : t ≤ m) :
    Lower m 1 t 2 (((m:ℝ) * Nat.log 2 m) ^ ((2:ℝ)/3) / 2975) := by
  obtain ⟨d,hd,hlo,hhi,hmul,hlog⟩ := grid_interval hm
  let M := d * 2^(4*d)
  have hM : M = d * 2^(4*d) := rfl
  intro f
  obtain ⟨n,hn,σ,u,Y,hu,hy,he⟩ := logLowerInterval (by omega) hM hlo hhi ht htm f
  refine ⟨n,hn,σ,u,Y,hu,hy,le_trans ?_ he⟩
  apply mul_le_mul_of_nonneg_right (grid_rate hM hmul hlog)
  apply sum_nonneg
  intro S _
  apply mul_nonneg ((f n hn σ).nonneg S)
  rw [Real.rpow_two]
  exact sq_nonneg _

end Voting
