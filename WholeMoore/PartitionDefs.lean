module

public import Mathlib.Data.ZMod.Basic

/-! The necessary quadratic residues of a compatible partition. -/

@[expose] public section
namespace MooreDensity

def partitionResidues (a c k : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ k → ¬p^2 ∣ k → ¬p ∣ a →
    IsSquare ((-1:ZMod p)^((c-1)/2) * c)

end MooreDensity
