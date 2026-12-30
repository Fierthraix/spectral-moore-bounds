module

public import Degree16890
public import Paired
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# A family with a quotient obstruction at a shared prime

For r prime in the residue class 131 modulo 432, with 30r−1 prime,
the two unit tests and the quotient determinant settle the full interval.
Class size 15 uses 3³ dividing 30r−15 and 3 dividing 15, both exactly.
-/

@[expose] public section
namespace MooreArithmetic
open SharpMoore.General
namespace ThirtyTimes

private theorem b_parity {m a : ℕ} (hm : m%4 = 2) (hd : a ∣ m) :
    (a%2 = 0 → (m/a)%2 = 1) ∧ (a%2 = 1 → (m/a)%4 = 2) := by
  have he : a%4 * (m/a%4) % 4 = 2 := by rw [← Nat.mul_mod, Nat.mul_div_cancel' hd, hm]
  have hb : ∀ i j : Fin 4, i.val*j.val%4 = 2 →
      (i.val%2=0 → j.val%2=1) ∧ (i.val%2=1 → j.val=2) := by decide
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] using
    hb ⟨a%4, Nat.mod_lt _ (by decide)⟩ ⟨m/a%4, Nat.mod_lt _ (by decide)⟩ he

private theorem odd_cancel {K : Type} [Field K] {x y : K} {b : ℕ} (hb : Odd b)
    (hs : IsSquare (x * y^b)) : IsSquare (x*y) := by
  by_cases hy : y = 0
  · rw [hy,mul_zero]
    exact ⟨0,by simp⟩
  obtain ⟨j,rfl⟩ := hb
  rw [pow_succ', ← mul_assoc] at hs
  exact IsSquare.of_mul_right (pow_ne_zero _ hy) hs ((even_two_mul j).isSquare_pow _)

private theorem class_sign {k a : ℕ} (hm : k*(k-1)%4 = 2)
    (hd : a ∣ k*(k-1)) (ha : a%2 = 1)
    (D : UnitTests k a (k*(k-1)/a+1)) (p : ℕ) [Fact p.Prime]
    (x : ℕ) (hx : k = p*x) (hu : (x:ZMod p) ≠ 0) :
    IsSquare ((-1:ZMod p)^((a+1)/2) * (-(a:ZMod p))) ∧
      ∀ y : ℕ, a = p*y → IsSquare ((-1:ZMod p)^((a+1)/2) * ((x:ZMod p)*y)) := by
  let b := k*(k-1)/a+1
  have hb : Odd b := Nat.odd_iff.mpr (by
    have := (b_parity hm hd).2 ha
    unfold b
    omega)
  have hh : k*(k-1)+a+b = 2*(b*((a+1)/2)) := by
    rw [← mul_assoc, mul_comm 2 b, mul_assoc, show 2*((a+1)/2) = a+1 by omega,
      Nat.mul_add, Nat.mul_one]
    unfold b
    rw [Nat.add_mul, Nat.div_mul_cancel hd, Nat.one_mul]
  have hpx : (k:ℤ) = (p:ℤ)^(2*0+1)*x := by rw [hx]; simp
  have hx' : ((x:ℤ):ZMod p) ≠ 0 := by rwa [Int.cast_natCast]
  constructor
  · have H := D.incEven p x a 0 0 _ hh hpx (by simp) hx'
    rw [pow_mul, hb.neg_one_pow, Int.cast_natCast] at H
    exact odd_cancel hb H
  · intro y hy
    have H := D.incOdd p x y 0 0 _ hh hpx (by rw [hy]; simp) hx'
    rw [pow_mul, hb.neg_one_pow, Int.cast_natCast, Int.cast_natCast] at H
    exact odd_cancel hb H

private theorem mod32 {n : ℕ} (h : n%32 = 24 ∨ n%32 = 20) : ¬ IsSquare n := by
  rintro ⟨y,rfl⟩
  rw [Nat.mul_mod] at h
  have ht : ∀ z : Fin 32, ¬(z.val*z.val%32 = 24 ∨ z.val*z.val%32 = 20) := by decide
  exact ht ⟨y%32, Nat.mod_lt _ (by decide)⟩ h

private theorem single_prime {r m : ℕ} (hr : Nat.Prime r) (hm : ¬ r ∣ m) :
    ¬ IsSquare (r*m) := by
  rintro ⟨x,hx⟩
  have hxx : r ∣ x*x := by rw [← hx]; exact dvd_mul_right _ _
  obtain ⟨y,hy⟩ := (hr.dvd_mul.mp hxx).elim id id
  apply hm
  refine ⟨y*y, Nat.eq_of_mul_eq_mul_left hr.pos ?_⟩
  rw [hx, hy]
  ring

private theorem even_cases {r a : ℕ} (hr : Nat.Prime r) (hc : r%432 = 131)
    (ha : a=2 ∨ a=6 ∨ a=10 ∨ a=30 ∨ a=2*r ∨ a=6*r ∨ a=10*r)
    (hd : a ∣ 30*r*(30*r-1)) (D : UnitTests (30*r) a (30*r*(30*r-1)/a+1)) :
    False := by
  have hm : 30*r*(30*r-1)%4 = 2 := by
    rw [Nat.mul_mod (30*r) (30*r-1), show 30*r%4 = 2 by omega, show (30*r-1)%4=1 by omega]
  have he : a%2 = 0 := by rcases ha with h|h|h|h|h|h|h <;> omega
  have hlt : a < 30*r := by rcases ha with h|h|h|h|h|h|h <;> omega
  have hs := odd_quotient hlt (by
    rw [Nat.add_sub_cancel, Nat.odd_iff]; exact (b_parity hm hd).1 he) D.toTests
  rcases ha with e|e|e|e|e|e|e <;> subst a
  · exact mod32 (Or.inl (by omega)) hs
  · exact mod32 (Or.inr (by omega)) hs
  · obtain ⟨x,hx⟩ := hs
    have h3 : x*x%3=2 := by rw [← hx]; omega
    rw [Nat.mul_mod] at h3
    exact (by decide : ∀ z : Fin 3, z.val*z.val%3 ≠ 2) ⟨x%3, Nat.mod_lt _ (by decide)⟩ h3
  · rw [show 30*r-30=3*(10*r-10) by omega] at hs
    exact single_prime Nat.prime_three (by omega) hs
  · rw [show 30*r-2*r=r*28 by omega] at hs
    exact single_prime hr (fun h => by have := Nat.le_of_dvd (by decide : 0<28) h; omega) hs
  · rw [show 30*r-6*r=r*24 by omega] at hs
    exact single_prime hr (fun h => by have := Nat.le_of_dvd (by decide : 0<24) h; omega) hs
  · rw [show 30*r-10*r=r*20 by omega] at hs
    exact single_prime hr (fun h => by have := Nat.le_of_dvd (by decide : 0<20) h; omega) hs


private theorem five_or_large {r : ℕ} (hr : Nat.Prime r) (hc : r%432 = 131)
    (h5 : IsSquare (-(r:ZMod 5))) (h30 : IsSquare (30:ZMod r)) : False := by
  have hr5 : (r:ZMod 5) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_prime hr]
    omega
  rw [← ZMod.natCast_mod r 5] at h5 hr5
  have hv : ∀ z : Fin 5, (z.val:ZMod 5) ≠ 0 → IsSquare (-(z.val:ZMod 5)) →
      z.val=1 ∨ z.val=4 := by decide
  have hj := hv ⟨r%5, Nat.mod_lt _ (by decide)⟩ hr5 h5
  change r%5=1 ∨ r%5=4 at hj
  have hh : jacobiSym 30 r = -1 := by
    rw [jacobiSym.mod_right 30 (Nat.odd_iff.mpr (by omega : r%2=1))]
    change jacobiSym 30 (r%120) = -1
    rcases (by omega : r%120=11 ∨ r%120=59) with e|e <;> rw [e] <;> norm_num
  exact (ZMod.nonsquare_of_jacobiSym_eq_neg_one hh) (by norm_cast)

private theorem odd_cases {r a : ℕ} (hr : Nat.Prime r) (hc : r%432 = 131)
    (ha : a=3 ∨ a=5 ∨ a=3*r ∨ a=5*r ∨ a=30*r-1 ∨ a=r ∨ a=15*r)
    (hd : a ∣ 30*r*(30*r-1)) (D : UnitTests (30*r) a (30*r*(30*r-1)/a+1)) :
    False := by
  let : Fact r.Prime := ⟨hr⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hm : 30*r*(30*r-1)%4 = 2 := by
    rw [Nat.mul_mod (30*r) (30*r-1), show 30*r%4 = 2 by omega, show (30*r-1)%4=1 by omega]
  have ho : a%2 = 1 := by rcases ha with h|h|h|h|h|h|h <;> omega
  have h3 := class_sign hm hd ho D 3 (10*r) (by omega)
    (by rw [ne_eq, ZMod.natCast_eq_zero_iff]; omega)
  have hr5 : ¬5 ∣ r := by rw [Nat.dvd_prime hr]; omega
  have h5 := class_sign hm hd ho D 5 (6*r) (by omega)
    (by rw [ne_eq, ZMod.natCast_eq_zero_iff]; omega)
  have ht : ((10*r:ℕ):ZMod 3) = 2 := by
    rw [← ZMod.natCast_mod, show 10*r%3=2 by omega]
    decide
  rcases ha with e|e|e|e|e|e|e <;> subst a
  · have H := h3.2 1 (by decide)
    rw [ht] at H
    exact (by decide : ¬ IsSquare ((-1:ZMod 3)^((3+1)/2)*(2*((1:ℕ):ZMod 3)))) H
  · exact (by decide : ¬ IsSquare ((-1:ZMod 3)^((5+1)/2)*(-((5:ℕ):ZMod 3)))) h3.1
  · have H := h3.2 r rfl
    have ho' : Odd ((3*r+1)/2) := Nat.odd_iff.mpr (by omega)
    rw [ho'.neg_one_pow, ht, ← ZMod.natCast_mod r 3, show r%3=2 by omega] at H
    exact (by decide : ¬ IsSquare ((-1:ZMod 3)*(2*((2:ℕ):ZMod 3)))) H
  · have H := h3.1
    have he : Even ((5*r+1)/2) := Nat.even_iff.mpr (by omega)
    rw [he.neg_one_pow, one_mul, ← ZMod.natCast_mod, show 5*r%3=1 by omega] at H
    exact (by decide : ¬ IsSquare (-((1:ℕ):ZMod 3))) H
  · have H := h3.1
    have ho' : Odd ((30*r-1+1)/2) := Nat.odd_iff.mpr (by omega)
    rw [ho'.neg_one_pow, neg_one_mul, neg_neg, ← ZMod.natCast_mod,
      show (30*r-1)%3=2 by omega] at H
    exact (by decide : ¬ IsSquare ((2:ℕ):ZMod 3)) H
  · have he : Even ((r+1)/2) := Nat.even_iff.mpr (by omega)
    have H := h5.1
    rw [he.neg_one_pow, one_mul] at H
    have R := (class_sign hm hd ho D r 30 (by omega)
      (by rw [ne_eq, ZMod.natCast_eq_zero_iff]; intro h
          have := Nat.le_of_dvd (by decide : 0<30) h
          omega)).2 1 (by simp)
    rw [he.neg_one_pow, one_mul, Nat.cast_one, mul_one] at R
    exact five_or_large hr hc H (by exact_mod_cast R)
  · have H := h5.2 (3*r) (by omega)
    have ho' : Odd ((15*r+1)/2) := Nat.odd_iff.mpr (by omega)
    rw [ho'.neg_one_pow, Nat.cast_mul, Nat.cast_mul] at H
    have hr' : (r:ZMod 5) ≠ 0 := by rwa [ne_eq, ZMod.natCast_eq_zero_iff]
    have hh : IsSquare ((-18:ZMod 5) * (r:ZMod 5)^2) := by
      convert H using 1
      push_cast
      ring
    have h₀ := IsSquare.of_mul_right (pow_ne_zero 2 hr') hh (even_two.isSquare_pow _)
    exact (by decide : ¬ IsSquare (-18:ZMod 5)) h₀


private theorem fifteen {r : ℕ} (hc : r%432 = 131)
    (D : UnitTests (30*r) 15 (30*r*(30*r-1)/15+1)) : False := by
  let x := (30*r-15)/27
  have hx : (↑(30*r:ℕ):ℤ)-15 = 3^(2*1+1)*(x:ℤ) := by unfold x; omega
  have hu : ((x:ℤ):ZMod 3) = 1 := by
    rw [Int.cast_natCast, ← ZMod.natCast_mod, show x%3=1 by unfold x; omega, Nat.cast_one]
  have hb : 30*r*(30*r-1)/15 = 2*r*(30*r-1) :=
    Nat.div_eq_of_eq_mul_left (by decide) (by ring)
  rw [hb] at D
  have hq := D.quotOdd (by omega) 3 x 5 1 0 (r*(30*r-1)+1)
    (by ring) (by simpa only [Nat.cast_ofNat] using hx) (by decide) (by rw [hu]; decide)
  have hv : Odd (r*(30*r-1)) :=
    (Nat.odd_iff.mpr (by omega : r%2=1)).mul (Nat.odd_iff.mpr (by omega))
  have he : Even (r*(30*r-1)+1) := by rw [Nat.odd_iff] at hv; rw [Nat.even_iff]; omega
  rw [he.neg_one_pow, hu, one_mul, one_mul] at hq
  exact (by decide : ¬ IsSquare ((5:ℤ):ZMod 3)) hq

private theorem full {r : ℕ} (hc : r%432 = 131)
    (D : UnitTests (30*r) (30*r) (30*r*(30*r-1)/(30*r)+1)) : False := by
  rw [Nat.mul_div_cancel_left _ (by omega : 0 < 30*r), Nat.sub_add_cancel (by omega)] at D
  let x := 10*r
  have hx : (↑(30*r:ℕ):ℤ) = 3^(2*0+1)*(x:ℤ) := by unfold x; omega
  have hu : ((x:ℤ):ZMod 3) = 2 := by
    rw [Int.cast_natCast, ← ZMod.natCast_mod, show x%3=2 by unfold x; omega]
    decide
  have hm : 30*r*(30*r-1)%4 = 2 := by
    rw [Nat.mul_mod (30*r) (30*r-1), show 30*r%4 = 2 by omega, show (30*r-1)%4=1 by omega]
  let h := (30*r*(30*r-1)+30*r+30*r)/2
  have ho : Odd h := Nat.odd_iff.mpr (by unfold h; omega)
  have sq := D.incOdd 3 x x 0 0 h (by unfold h; omega) hx hx (by rw [hu]; decide)
  rw [ho.neg_one_pow, hu, show (2:ZMod 3)*2=1 by decide, one_pow, mul_one] at sq
  exact (by decide : ¬ IsSquare (-1:ZMod 3)) sq

/-- A parameterized closed interval containing the case r = 563.
Neither primality condition is inferred from the residue class. -/
theorem plateau {r : ℕ} (hr : Nat.Prime r) (hc : r%432 = 131)
    (hq : Nat.Prime (30*r-1)) : Plateau (30*r) := by
  apply unit_plateau (by omega) ((isPrimePow_nat_iff _).mpr ⟨_,1,hq,by decide,pow_one _⟩)
  intro a ha hu hd D
  rcases split_classes rfl hr hq ha hu hd with h | ⟨m, hm, hm'⟩
  · exact odd_cases hr hc (by omega) hd D
  have h : ∀ z : Fin 31, z.val ∣ 30 →
      z.val=1 ∨ z.val=2 ∨ z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=10 ∨ z.val=15 ∨ z.val=30 :=
    by decide
  have hle := Nat.le_of_dvd (by decide : 0 < 30) hm
  rcases hm' with e | e <;> subst a
  · rcases h ⟨m, by omega⟩ hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · omega
    · exact even_cases hr hc (by omega) hd D
    · exact odd_cases hr hc (by omega) hd D
    · exact odd_cases hr hc (by omega) hd D
    · exact even_cases hr hc (by omega) hd D
    · exact even_cases hr hc (by omega) hd D
    · exact fifteen hc D
    · exact even_cases hr hc (by omega) hd D
  · rcases h ⟨m, by omega⟩ hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact odd_cases hr hc (by omega) hd D
    · exact even_cases hr hc (by omega) hd D
    · exact odd_cases hr hc (by omega) hd D
    · exact odd_cases hr hc (by omega) hd D
    · exact even_cases hr hc (by omega) hd D
    · exact even_cases hr hc (by omega) hd D
    · exact odd_cases hr hc (by omega) hd D
    · exact full hc D

end ThirtyTimes
end MooreArithmetic
