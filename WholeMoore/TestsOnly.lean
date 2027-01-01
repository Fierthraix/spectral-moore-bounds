module

public import Mathlib.FieldTheory.Finite.Basic

/-!
# Arithmetic necessary conditions for a degree-k extremal configuration

Here a is the class size and b is the number of classes on each side.
-/

@[expose] public section
namespace SharpMoore.General

structure Tests (k a b : ℕ) : Prop where
  residue (p : ℕ) [Fact p.Prime] (u : ℤ) (h : ℕ)
      (hd : k*(k-1)+a+b = 2*h) (hpu : (p:ℤ)*u = k) (hu : (u:ZMod p) ≠ 0) :
      IsSquare ((-1:ZMod p)^h * (1-(b:ZMod p))) ∧
        ((a:ZMod p) ≠ 0 → IsSquare ((-1:ZMod p)^h * (-(a:ZMod p))^b))
  quotient (p : ℕ) [Fact p.Prime] : IsSquare (((k:ZMod p)-a)^(b-1) * (k:ZMod p)^2)
  quotient_stack (p : ℕ) [Fact p.Prime] (u : ℤ) (h : ℕ)
      (hd : b+1 = 2*h) (hpu : (p:ℤ)*u = (k:ℤ)-a) (hu : (u:ZMod p) ≠ 0) :
      IsSquare ((-1:ZMod p)^h * (-(a:ZMod p))) ∧ IsSquare ((-1:ZMod p)^h * (-(b:ZMod p)))
  incidence (p : ℕ) [Fact p.Prime] (hn : (k:ZMod p) ≠ 0) :
      IsSquare ((k:ZMod p)^(k*(k-1)+a-b) * (((k:ZMod p)-a)^(b-1) * (k:ZMod p)^2))
  incidence_rat : IsSquare ((k:ℚ)^(k*(k-1)+a-b) * (((k:ℚ)-a)^(b-1) * (k:ℚ)^2))
  quotient_rat : IsSquare (((k:ℚ)-a)^(b-1) * (k:ℚ)^2)

end SharpMoore.General
