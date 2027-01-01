module

public import ArtinDefs
public import Mathlib.Data.Nat.PrimeFin

/-! The finite exclusion count for a prescribed largest odd square. -/

@[expose] public section
namespace MooreDensity
open Finset

def squareRootSet (d Y X : ℕ) :=
  X.primesLE.filter (fun q => q%4=3 ∧ d^2 ∣ q+1 ∧ ∀ p ∈ artinPrimes Y, ¬ (d*p)^2 ∣ q+1)

noncomputable def squareFactor (d : ℕ) : ℝ :=
  (∏ p ∈ d.primeFactors, (((p:ℝ)^2-1) / ((p:ℝ)^2-p-1))) / (d:ℝ)^2

end MooreDensity
