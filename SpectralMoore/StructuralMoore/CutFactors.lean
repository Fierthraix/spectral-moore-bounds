module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Consequences of prime factors congruent to one modulo three

Every divisor inherits the congruence. Also −3 is a square modulo each
prime factor, by the period of the Jacobi symbol from quadratic reciprocity.
-/

@[expose] public section
namespace MooreArithmetic

/-- The congruence on all primes dividing M propagates to all divisors. -/
theorem mod_three_of_dvd {x M : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ M → p % 3 = 1) (hx : x ∣ M) : x % 3 = 1 := by
  induction x using Nat.recOnMul with
  | zero => exact (by decide : 3 % 3 ≠ 1).elim (h 3 Nat.prime_three ((dvd_zero 3).trans hx))
  | one => decide
  | prime p hp => exact h p hp hx
  | mul a b ha hb =>
    rw [Nat.mul_mod, ha (dvd_of_mul_right_dvd hx), hb (dvd_of_mul_left_dvd hx)]

/-- For every prime congruent to one modulo three, −3 is a square. -/
theorem negative_three {p : ℕ} (hp : p.Prime) (hm : p % 3 = 1) :
    IsSquare (-3 : ZMod p) := by
  let _ : Fact (p.Prime) := ⟨hp⟩
  have ho := hp.odd_of_ne_two (by omega)
  have hj : jacobiSym (-3) p = 1 := by
    rw [jacobiSym.mod_right (-3) ho]
    change jacobiSym (-3) (p % 12) = 1
    have h2 := Nat.odd_iff.mp ho
    have h12 : p % 12 = 1 ∨ p % 12 = 7 := by omega
    rcases h12 with h | h <;> rw [h] <;> norm_num
  simpa using ZMod.isSquare_of_jacobiSym_eq_one hj

end MooreArithmetic
