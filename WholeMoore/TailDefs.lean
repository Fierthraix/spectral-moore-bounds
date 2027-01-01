module

public import WeightMass
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.Divisors

/-! The sieve prime set and mass for the progression d²v−1. -/

@[expose] public section
namespace MooreDensity

def tailP (d E : ℕ) := E.primesLE.filter fun p => ¬p ∣ d

noncomputable def tailMass (d E : ℕ) : ℝ :=
  weightMass (tailP d E) (fun p => 1/(p:ℝ)) E

end MooreDensity
