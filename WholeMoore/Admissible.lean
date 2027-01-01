module

public import OddException
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dyadic rectangles of admissible odd divisor pairs
-/

@[expose] public section
noncomputable section
namespace MooreDensity

open Finset
open scoped Classical

def admissible (x z : ℕ) : Prop :=
  1<x ∧ Odd x ∧ Odd z ∧ OddLocal x z ∧ (2*x*z-1).Prime

def orient (flip : Bool) (u v : ℕ) : Prop :=
  if flip then admissible v u else admissible u v

def boxPairs (flip : Bool) (i j : ℕ) : Finset (ℕ × ℕ) :=
  ((Ico (2^i) (2^(i+1))) ×ˢ (Ico (2^j) (2^(j+1)))).filter fun w => orient flip w.1 w.2

/-- The uniform dyadic estimate needed in both coordinate orders. -/
def rectangleBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ I : ℕ, ∀ (flip : Bool) (i j : ℕ), I ≤ i → i ≤ j →
    ((boxPairs flip i j).card:ℝ) ≤ C * (2:ℝ)^(i+j) / ((i:ℝ)^(3/2:ℝ)*j)

end MooreDensity
end
