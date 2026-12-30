module

public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.NumberTheory.LucasPrimality
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Composite cofactors for exponents 49, 67 and 73

Lucas certificates prove primality. The nonsquare in each case follows
from Euler's criterion, with modular exponentiation checked in the kernel.
-/

@[expose] public section
namespace MooreArithmetic

private theorem prime4363953127297 : Nat.Prime 4363953127297 := by
  apply lucas_primality 4363953127297 5
  · change (5 : ZMod 4363953127297)^4363953127296 = 1
    reduce_mod_char
  intro t ht hd
  rw [show 4363953127297-1 = 2*2*2*2*2*2*2*3*7*7*127*337*5419 by decide] at hd
  simp only [ht.dvd_mul, ht.ne_one, false_or, or_assoc,
    Nat.dvd_prime (show Nat.Prime 2 by norm_num),
    Nat.dvd_prime (show Nat.Prime 3 by norm_num),
    Nat.dvd_prime (show Nat.Prime 7 by norm_num),
    Nat.dvd_prime (show Nat.Prime 127 by norm_num),
    Nat.dvd_prime (show Nat.Prime 337 by norm_num),
    Nat.dvd_prime (show Nat.Prime 5419 by norm_num)] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem exp49 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p%12 = 1 ∧ q%12 = 7 ∧
    ¬IsSquare ((p:ℕ) : ZMod q) ∧ 2^49+1 = 3*(p*q) := by
  refine ⟨4363953127297, 43, prime4363953127297, (show Nat.Prime 43 by norm_num),
    by decide, by decide, ?_, by decide⟩
  let : Fact (Nat.Prime 43) := ⟨(show Nat.Prime 43 by norm_num)⟩
  change ¬IsSquare (4363953127297 : ZMod 43)
  rw [ZMod.euler_criterion 43 (by decide : (4363953127297 : ZMod 43) ≠ 0)]
  reduce_mod_char
  decide

private theorem prime7327657 : Nat.Prime 7327657 := by
  apply lucas_primality 7327657 19
  · change (19 : ZMod 7327657)^7327656 = 1
    reduce_mod_char
  intro t ht hd
  rw [show 7327657-1 = 2*2*2*3*3*7*7*31*67 by decide] at hd
  simp only [ht.dvd_mul, ht.ne_one, false_or, or_assoc,
    Nat.dvd_prime (show Nat.Prime 2 by norm_num),
    Nat.dvd_prime (show Nat.Prime 3 by norm_num),
    Nat.dvd_prime (show Nat.Prime 7 by norm_num),
    Nat.dvd_prime (show Nat.Prime 31 by norm_num),
    Nat.dvd_prime (show Nat.Prime 67 by norm_num)] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem prime1058389 : Nat.Prime 1058389 := by
  apply lucas_primality 1058389 2
  · change (2 : ZMod 1058389)^1058388 = 1
    reduce_mod_char
  intro t ht hd
  rw [show 1058389-1 = 2*2*3*89*991 by decide] at hd
  simp only [ht.dvd_mul, ht.ne_one, false_or, or_assoc,
    Nat.dvd_prime (show Nat.Prime 2 by norm_num),
    Nat.dvd_prime (show Nat.Prime 3 by norm_num),
    Nat.dvd_prime (show Nat.Prime 89 by norm_num),
    Nat.dvd_prime (show Nat.Prime 991 by norm_num)] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem prime2385608807 : Nat.Prime 2385608807 := by
  apply lucas_primality 2385608807 5
  · change (5 : ZMod 2385608807)^2385608806 = 1
    reduce_mod_char
  intro t ht hd
  rw [show 2385608807-1 = 2*7*7*23*1058389 by decide] at hd
  simp only [ht.dvd_mul, ht.ne_one, false_or, or_assoc,
    Nat.dvd_prime (show Nat.Prime 2 by norm_num),
    Nat.dvd_prime (show Nat.Prime 7 by norm_num),
    Nat.dvd_prime (show Nat.Prime 23 by norm_num),
    Nat.dvd_prime prime1058389] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem prime6713103182899 : Nat.Prime 6713103182899 := by
  apply lucas_primality 6713103182899 19
  · change (19 : ZMod 6713103182899)^6713103182898 = 1
    reduce_mod_char
  intro t ht hd
  rw [show 6713103182899-1 = 2*3*7*67*2385608807 by decide] at hd
  simp only [ht.dvd_mul, ht.ne_one, false_or, or_assoc,
    Nat.dvd_prime (show Nat.Prime 2 by norm_num),
    Nat.dvd_prime (show Nat.Prime 3 by norm_num),
    Nat.dvd_prime (show Nat.Prime 7 by norm_num),
    Nat.dvd_prime (show Nat.Prime 67 by norm_num),
    Nat.dvd_prime prime2385608807] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem exp67 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p%12 = 1 ∧ q%12 = 7 ∧
    ¬IsSquare ((p:ℕ) : ZMod q) ∧ 2^67+1 = 3*(p*q) := by
  refine ⟨7327657, 6713103182899, prime7327657, prime6713103182899,
    by decide, by decide, ?_, by decide⟩
  let : Fact (Nat.Prime 6713103182899) := ⟨prime6713103182899⟩
  change ¬IsSquare (7327657 : ZMod 6713103182899)
  rw [ZMod.euler_criterion 6713103182899 (by decide : (7327657 : ZMod 6713103182899) ≠ 0)]
  reduce_mod_char
  decide

private theorem prime408485041 : Nat.Prime 408485041 := by
  apply lucas_primality 408485041 14
  · change (14 : ZMod 408485041)^408485040 = 1
    reduce_mod_char
  intro t ht hd
  rw [show 408485041-1 = 2*2*2*2*3*5*643*2647 by decide] at hd
  simp only [ht.dvd_mul, ht.ne_one, false_or, or_assoc,
    Nat.dvd_prime (show Nat.Prime 2 by norm_num),
    Nat.dvd_prime (show Nat.Prime 3 by norm_num),
    Nat.dvd_prime (show Nat.Prime 5 by norm_num),
    Nat.dvd_prime (show Nat.Prime 643 by norm_num),
    Nat.dvd_prime (show Nat.Prime 2647 by norm_num)] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

private theorem prime1795918038741070627 : Nat.Prime 1795918038741070627 := by
  apply lucas_primality 1795918038741070627 3
  · change (3 : ZMod 1795918038741070627)^1795918038741070626 = 1
    reduce_mod_char
  intro t ht hd
  rw [show 1795918038741070627-1 = 2*3*73*811*12377*408485041 by decide] at hd
  simp only [ht.dvd_mul, ht.ne_one, false_or, or_assoc,
    Nat.dvd_prime (show Nat.Prime 2 by norm_num),
    Nat.dvd_prime (show Nat.Prime 3 by norm_num),
    Nat.dvd_prime (show Nat.Prime 73 by norm_num),
    Nat.dvd_prime (show Nat.Prime 811 by norm_num),
    Nat.dvd_prime (show Nat.Prime 12377 by norm_num),
    Nat.dvd_prime prime408485041] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem exp73 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p%12 = 1 ∧ q%12 = 7 ∧
    ¬IsSquare ((p:ℕ) : ZMod q) ∧ 2^73+1 = 3*(p*q) := by
  refine ⟨1753, 1795918038741070627, (show Nat.Prime 1753 by norm_num), prime1795918038741070627,
    by decide, by decide, ?_, by decide⟩
  let : Fact (Nat.Prime 1795918038741070627) := ⟨prime1795918038741070627⟩
  change ¬IsSquare (1753 : ZMod 1795918038741070627)
  rw [ZMod.euler_criterion 1795918038741070627 (by decide : (1753 : ZMod 1795918038741070627) ≠ 0)]
  reduce_mod_char
  decide

end MooreArithmetic
