import Mathlib

open Filter Topology
open scoped BigOperators Classical

/-- Exactly one divisor of k lies strictly between n and m. -/
def erdos692ExactlyOneDivisorIn (n m k : ℕ) : Prop :=
  ∃! d : ℕ, n < d ∧ d < m ∧ d ∣ k

/-- Natural density, using the proportions in [0, x). -/
def erdos692HasDensity (A : Set ℕ) (t : ℝ) : Prop :=
  Tendsto
    (fun x : ℕ => (((Finset.range x).filter fun k => k ∈ A).card : ℝ) / (x : ℝ))
    atTop (nhds t)

noncomputable def erdos692Density (n m : ℕ) : ℝ :=
  if h : ∃ t, erdos692HasDensity {k | erdos692ExactlyOneDivisorIn n m k} t then
    h.choose
  else 0

/-- The exact density candidate obtained by counting in one period. -/
def erdos692PeriodDensity (n m : ℕ) : ℚ :=
  let period := (Finset.Ioo n m).lcm id
  let count := ((Finset.range period).filter fun k =>
    ((Finset.Ioo n m).filter fun d => d ∣ k).card = 1).card
  (count : ℚ) / (period : ℚ)

/-- The proportion of integers avoiding all prime divisors in (a, b]. -/
def erdos692PrimeAvoidance (a b : ℕ) : ℚ :=
  ∏ p ∈ (Finset.Ioc a b).filter fun p => p.Prime, (1 - 1 / (p : ℚ))

def erdos692PrimeCutoff (n a : ℕ) : Set ℕ :=
  {b | a < b ∧ erdos692PrimeAvoidance a b < 1 / (2 * ((n : ℚ) + 1))}

/-- The two least cutoffs and period counts give all globally maximizing endpoints. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n → ∃ a b : ℕ,
    IsLeast (erdos692PrimeCutoff n n) a ∧
    IsLeast (erdos692PrimeCutoff n a) b ∧
    (∀ m : ℕ, n + 2 ≤ m →
      erdos692HasDensity {k | erdos692ExactlyOneDivisorIn n m k}
        (erdos692PeriodDensity n m : ℝ)) ∧
    (∀ m : ℕ,
      (n + 2 ≤ m ∧ ∀ j : ℕ, n + 2 ≤ j →
        erdos692Density n j ≤ erdos692Density n m) ↔
      (n + 2 ≤ m ∧ m ≤ b ∧ ∀ j : ℕ, n + 2 ≤ j → j ≤ b →
        erdos692PeriodDensity n j ≤ erdos692PeriodDensity n m))
