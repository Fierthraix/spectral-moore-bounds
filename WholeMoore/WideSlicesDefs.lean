module

public import WideInitial
public import ShiftCost
public import ShiftArithmetic

/-!
# Covering a slice by two free integral progressions
-/

@[expose] public section
namespace MooreDensity.DetBox.Wide
noncomputable section


open Finset
open scoped Classical

def atoms (C : ℝ) (f : Bool) (e n : ℤ) (m j d A B : ℕ) :=
  (range (axis m d) ×ˢ range (axis m j)).filter fun z =>
    1 ≤ C*(1+((min j d:ℕ):ℝ))^(37/50:ℝ)*tilt f m*Soft.survive (smallP (min j d / 2))
      (clippedShift f e n m A B z.1 z.2)

def decode (f : Bool) (m A B : ℕ) (z : ℕ × ℕ) :=
  let r := A+m^2*z.1
  let s := B+m^2*z.2
  if f then s*(r+m) else m*((r*s+1)/m+s)

def sliver (C : ℝ) (f : Bool) (e n : ℤ) (m j d : ℕ) (z w : ℕ × ℕ) :=
  let A := offset m z.1 w.1
  let B := offset m z.2 w.2
  (atoms C f e n m j d A B).image (decode f m A B)

def slices (C : ℝ) (f : Bool) (j d m : ℕ) :=
  signs.biUnion fun σ => (initial f m).biUnion fun z =>
    (pre f σ.1 σ.2 m z).biUnion (sliver C f σ.1 σ.2 m j d z)

end
end MooreDensity.DetBox.Wide

