module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Filter

/-! Integer cutoffs for the dyadic sieve. -/

@[expose] public section
namespace MooreDensity

def level (i : ℕ) : ℕ := 2^(i/100)

def threshold (i : ℕ) : ℕ := 2^(i/2000)

def smallP (i : ℕ) : Finset ℕ :=
  (Finset.range (threshold i + 1)).filter (fun p => p.Prime ∧ 5 ≤ p)

def largeP (i j : ℕ) : Finset ℕ := smallP j \ smallP i

end MooreDensity

