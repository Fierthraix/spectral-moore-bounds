module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Shifted primes with squarefree odd part, and the finite Artin products. -/

@[expose] public section
namespace MooreDensity
open Finset
open scoped Classical

def oddFree (k : ℕ) : Prop := ∀ p : ℕ, p.Prime → 2 < p → ¬p^2 ∣ k

noncomputable def artinSuccess (X : ℕ) :=
  X.primesLE.filter (fun q => q%4=3 ∧ oddFree (q+1))

def artinPrimes (Y : ℕ) := Y.primesLE.filter (fun p => 2 < p)

def artinSet (Y X : ℕ) :=
  X.primesLE.filter (fun q => q%4=3 ∧ ∀ p ∈ artinPrimes Y, ¬ p^2 ∣ (q+1))

noncomputable def artinPartial (Y : ℕ) : ℝ :=
  (1/2) * ∏ p ∈ artinPrimes Y, (1 - 1 / ((p:ℝ)*(p-1)))

noncomputable def artin : ℝ := ⨅ Y : ℕ, artinPartial Y

end MooreDensity

