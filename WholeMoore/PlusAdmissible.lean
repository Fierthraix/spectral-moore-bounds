module

public import PlusException
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dyadic rectangles for nonsquare odd class sizes
-/

@[expose] public section
noncomputable section
namespace MooreDensity

open Finset
open scoped Classical

def plusBad (m : ℕ) : Prop :=
  ∃ x z : ℕ, m=x*z ∧ 1<x ∧ Odd x ∧ Even z ∧ 0<z ∧ ¬IsSquare x ∧ PlusLocal x z

def plusAdmissible (x z : ℕ) : Prop :=
  1<x ∧ Odd x ∧ Even z ∧ 0<z ∧ ¬IsSquare x ∧ PlusLocal x z ∧ (2*x*z-1).Prime

def plusOrient (flip : Bool) (u v : ℕ) : Prop :=
  if flip then plusAdmissible v u else plusAdmissible u v

def plusBoxPairs (flip : Bool) (i j : ℕ) : Finset (ℕ × ℕ) :=
  ((Ico (2^i) (2^(i+1))) ×ˢ (Ico (2^j) (2^(j+1)))).filter fun w => plusOrient flip w.1 w.2

/-- The uniform dyadic estimate needed in both coordinate orders. -/
def plusRectangleBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ I : ℕ, ∀ (flip : Bool) (i j : ℕ), I ≤ i → i ≤ j →
    ((plusBoxPairs flip i j).card:ℝ) ≤ C * (2:ℝ)^(i+j) / ((i:ℝ)^(3/2:ℝ)*j)

end MooreDensity
end
