module

public import Dyadic
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Dyadic rectangles, hyperbolic summation, and boundary terms. -/

@[expose] public section

namespace MooreDensity

open Finset

noncomputable def rect (A : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ x ∈ Ico (2 ^ i) (2 ^ (i + 1)), ∑ z ∈ Ico (2 ^ j) (2 ^ (j + 1)), A x z

noncomputable def below (A : ℕ → ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ x ∈ range (X + 1), ∑ z ∈ range (X + 1), if x * z ≤ X then A x z else 0

noncomputable def boundary (A : ℕ → ℕ → ℝ) (t X : ℕ) : ℝ :=
  ∑ x ∈ range (X + 1), ∑ z ∈ range (X + 1), if x * z ≤ X ∧ x < t then A x z else 0

end MooreDensity
