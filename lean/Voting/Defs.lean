import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold

/-! Fixed model of unit-sum, top-t committee selection. No algorithm is part of
the instance. Rates use real exponents and raw moments of total welfare. -/
open Finset
noncomputable section
namespace Voting

abbrev Committee (m k : ℕ) := {S : Finset (Fin m) // S.card = k}
abbrev Profile (m t n : ℕ) := Fin n → (Fin t ↪ Fin m)
abbrev Utility (m n : ℕ) := Fin n → Fin m → ℝ

variable {m k t n : ℕ}

/-- At each position the reported name maximizes utility among the remaining
candidates. Tied names may be ordered arbitrarily. -/
structure Valid (σ : Profile m t n) (u : Utility m n) : Prop where
  nonneg : ∀ i a, 0 ≤ u i a
  unit : ∀ i, ∑ a, u i a = 1
  top : ∀ i (r : Fin t) a, (∀ j : Fin t, j < r → σ i j ≠ a) → u i a ≤ u i (σ i r)

def value (v : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  if h : S.Nonempty then S.sup' h v else 0

def welfare (u : Utility m n) (S : Committee m k) : ℝ :=
  ∑ i, value (u i) S.val

structure Lottery (m k : ℕ) where
  mass : Committee m k → ℝ
  nonneg : ∀ S, 0 ≤ mass S
  total : ∑ S, mass S = 1

abbrev Rule (m k t : ℕ) := (n : ℕ) → 0 < n → Profile m t n → Lottery m k

def moment (p : ℝ) (u : Utility m n) (μ : Lottery m k) : ℝ :=
  ∑ S, μ.mass S * welfare u S ^ p

/-- Comparison with every Y is equivalent to comparison with an optimum.
Cross multiplication handles a zero denominator without real division by zero. -/
def Upper (m k t : ℕ) (p D : ℝ) : Prop :=
  ∃ f : Rule m k t, ∀ (n : ℕ) (hn : 0 < n) (σ : Profile m t n) (u : Utility m n),
    Valid σ u → ∀ Y : Committee m k, welfare u Y ^ p ≤ D * moment p u (f n hn σ)

def Lower (m k t : ℕ) (p D : ℝ) : Prop :=
  ∀ f : Rule m k t, ∃ (n : ℕ) (hn : 0 < n) (σ : Profile m t n) (u : Utility m n)
    (Y : Committee m k), Valid σ u ∧ 0 < welfare u Y ∧
      D * moment p u (f n hn σ) ≤ welfare u Y ^ p

/-- A sample contains just the reports indexed by the observed subset. -/
abbrev SampleRule (m k t s : ℕ) := (n : ℕ) → 0 < n →
  (I : Committee n (min s n)) → (↥I.val → (Fin t ↪ Fin m)) → Lottery m k

def observed {s : ℕ} (f : SampleRule m k t s) (hn : 0 < n)
    (σ : Profile m t n) (u : Utility m n) (p : ℝ) : ℝ :=
  (∑ I : Committee n (min s n), moment p u (f n hn I (fun i => σ i.val))) /
    (Fintype.card (Committee n (min s n)) : ℝ)

def SampleUpper (m k t s : ℕ) (p D : ℝ) : Prop :=
  ∃ f : SampleRule m k t s, ∀ (n : ℕ) (hn : 0 < n) (σ : Profile m t n)
    (u : Utility m n), Valid σ u → ∀ Y : Committee m k,
      welfare u Y ^ p ≤ D * observed f hn σ u p

def SampleLower (m k t s : ℕ) (p D : ℝ) : Prop :=
  ∀ f : SampleRule m k t s, ∃ (n : ℕ) (hn : 0 < n) (σ : Profile m t n)
    (u : Utility m n) (Y : Committee m k), Valid σ u ∧ 0 < welfare u Y ∧
      D * observed f hn σ u p ≤ welfare u Y ^ p

def firstRate (m k t : ℕ) : ℝ :=
  max (min ((m : ℝ) / k) (Real.sqrt m)) ((m : ℝ) / ((k : ℝ) * t))

def rate (p : ℝ) (m k t : ℕ) : ℝ :=
  let x := (m : ℝ) / (k : ℝ)^2
  let h := if p = 1 then 1 else 1 + Real.log x
  if x ≤ 1 then ((m : ℝ) / k)^p
  else (k : ℝ)^p * max ((x*h)^(p/(p+1))) (min x ((x/t)^p))

def sampleRate (p : ℝ) (m k t s : ℕ) : ℝ :=
  let x := (m : ℝ) / (k : ℝ)^2
  if x ≤ 1 then ((m : ℝ) / k)^p
  else min ((k : ℝ)^p * x) (max (rate p m k t) ((k : ℝ)^p * (x*k/s)^(p/(p+1))))

def First : Prop :=
  ∀ m k t : ℕ, 0 < k → k ≤ m → 0 < t → t ≤ m →
    Upper m k t 1 (16 * firstRate m k t) ∧ Lower m k t 1 (firstRate m k t / 8)

def AllMoments : Prop :=
  ∀ p : ℝ, 1 ≤ p → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ m k t : ℕ, 0 < k → k ≤ m → 0 < t → t ≤ m →
      Upper m k t p (C * rate p m k t) ∧ Lower m k t p (c * rate p m k t)

def SampleMoments : Prop :=
  ∀ p : ℝ, 1 < p → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ m k t s : ℕ, 0 < k → k ≤ m → 0 < t → t ≤ m → 0 < s →
      SampleUpper m k t s p (C * sampleRate p m k t s) ∧
      SampleLower m k t s p (c * sampleRate p m k t s)

end Voting
