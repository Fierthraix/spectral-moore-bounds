module
public import OddFamily

/-!
# Larger instances of the odd-degree plateau

All primality certificates use the Lucas criterion with base 3.
-/

@[expose] public section
namespace SharpMoore.General.OddFamily

private theorem prime768614336404564651 : Nat.Prime 768614336404564651 := by
  apply lucas_primality 768614336404564651 3
  · change (3 : ZMod 768614336404564651)^768614336404564650 = 1
    reduce_mod_char
  intro t ht hd
  rw [show 768614336404564651-1 = 2*3*5*5*7*11*13*31*41*61*151*331*1321 by decide] at hd
  simp only [ht.dvd_mul,ht.ne_one,false_or,or_assoc,
    Nat.dvd_prime (show Nat.Prime 2 by norm_num),
    Nat.dvd_prime (show Nat.Prime 3 by norm_num),
    Nat.dvd_prime (show Nat.Prime 5 by norm_num),
    Nat.dvd_prime (show Nat.Prime 7 by norm_num),
    Nat.dvd_prime (show Nat.Prime 11 by norm_num),
    Nat.dvd_prime (show Nat.Prime 13 by norm_num),
    Nat.dvd_prime (show Nat.Prime 31 by norm_num),
    Nat.dvd_prime (show Nat.Prime 41 by norm_num),
    Nat.dvd_prime (show Nat.Prime 61 by norm_num),
    Nat.dvd_prime (show Nat.Prime 151 by norm_num),
    Nat.dvd_prime (show Nat.Prime 331 by norm_num),
    Nat.dvd_prime (show Nat.Prime 1321 by norm_num)] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

theorem degree2305843009213693953 : Plateau 2305843009213693953 :=
  plateau (r := 61) (p := 768614336404564651) (by decide) (by decide) (by decide)
    (by decide) (by decide) prime768614336404564651

private theorem prime22366891 : Nat.Prime 22366891 := by
  apply lucas_primality 22366891 3
  · change (3 : ZMod 22366891)^22366890 = 1
    reduce_mod_char
  intro t ht hd
  rw [show 22366891-1 = 2*3*3*5*7*13*2731 by decide] at hd
  simp only [ht.dvd_mul,ht.ne_one,false_or,or_assoc,
    Nat.dvd_prime (show Nat.Prime 2 by norm_num),
    Nat.dvd_prime (show Nat.Prime 3 by norm_num),
    Nat.dvd_prime (show Nat.Prime 5 by norm_num),
    Nat.dvd_prime (show Nat.Prime 7 by norm_num),
    Nat.dvd_prime (show Nat.Prime 13 by norm_num),
    Nat.dvd_prime (show Nat.Prime 2731 by norm_num)] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

private theorem prime201487636602438195784363 : Nat.Prime 201487636602438195784363 := by
  apply lucas_primality 201487636602438195784363 3
  · change (3 : ZMod 201487636602438195784363)^201487636602438195784362 = 1
    reduce_mod_char
  intro t ht hd
  rw [show 201487636602438195784363-1 = 2*3*7*79*2731*8191*121369*22366891 by decide] at hd
  simp only [ht.dvd_mul,ht.ne_one,false_or,or_assoc,
    Nat.dvd_prime (show Nat.Prime 2 by norm_num),
    Nat.dvd_prime (show Nat.Prime 3 by norm_num),
    Nat.dvd_prime (show Nat.Prime 7 by norm_num),
    Nat.dvd_prime (show Nat.Prime 79 by norm_num),
    Nat.dvd_prime (show Nat.Prime 2731 by norm_num),
    Nat.dvd_prime (show Nat.Prime 8191 by norm_num),
    Nat.dvd_prime (show Nat.Prime 121369 by norm_num),
    Nat.dvd_prime prime22366891] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

theorem degree604462909807314587353089 : Plateau 604462909807314587353089 :=
  plateau (r := 79) (p := 201487636602438195784363) (by decide) (by decide) (by decide)
    (by decide) (by decide) prime201487636602438195784363

end SharpMoore.General.OddFamily

