module

public import Mathlib.Analysis.PSeries

/-! Local centered factors and products of their variances. -/

@[expose] public section
namespace MooreDensity

noncomputable def factor (g : ℕ → ℝ) (B : ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  ∏ p ∈ s, (g p - B p) / (1 - g p)

noncomputable def score (g : ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  ∏ p ∈ s, g p / (1 - g p)

end MooreDensity
