module

public import TestsOnly
import Mathlib.Tactic.Ring

/-! Odd exceptional class sizes in degrees divisible by four. -/

@[expose] public section
namespace MooreDensity
open SharpMoore.General

structure PlusLocal (x z : ℕ) : Prop where
  left (p : ℕ) [Fact p.Prime] (hd : p ∣ x) (hv : ¬p ∣ x/p) (hn : ¬p ∣ 2*z-1) :
    IsSquare (1 - 2*(z:ZMod p))
  right (p : ℕ) [Fact p.Prime] (hd : p ∣ z) (hv : ¬p ∣ z/p) (hn : ¬p ∣ x) :
    IsSquare (-(if x%4=3 then (1:ZMod p) else -1) * x)
  quot (p : ℕ) [Fact p.Prime] (hd : p ∣ 2*z-1) (hv : ¬ p ∣ (2*z-1)/p) (hn : ¬p ∣ x) :
    IsSquare (x:ZMod p)

variable {k x z b : ℕ}

private theorem stack (hk : k=2*x*z) (hz : 0 < z) (hb4 : b%4=1)
    (E : Tests k x b) (p : ℕ) [Fact p.Prime] (hd : p ∣ x*(2*z-1))
    (hv : ¬p ∣ x*(2*z-1)/p) : IsSquare (x:ZMod p) ∧ IsSquare (b:ZMod p) := by
  have he : p*(x*(2*z-1)/p) = k-x := by
    rw [Nat.mul_div_cancel' hd,Nat.mul_sub,mul_one,hk,mul_left_comm x 2,mul_assoc]
  have hle : x ≤ k := by
    rw [hk,mul_comm 2,mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have ht := E.quotient_stack p (x*(2*z-1)/p:ℕ) ((b+1)/2) (by omega)
    (by rw [← Nat.cast_sub hle]; exact_mod_cast he)
    (by rwa [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff])
  have he' : Odd ((b+1)/2) := Nat.odd_iff.mpr (by omega)
  simpa only [he'.neg_one_pow,neg_mul_neg,one_mul] using ht

theorem plus_local (hk : k=2*x*z) (hx : 1<x) (hxo : Odd x) (hze : Even z) (hz : 0 < z)
    (E : Tests k x (k*(k-1)/x+1)) : PlusLocal x z := by
  let b := k*(k-1)/x+1
  have hb : b=2*z*(k-1)+1 := by
    unfold b
    rw [show k*(k-1)=x*(2*z*(k-1)) by rw [hk];ring,Nat.mul_div_cancel_left _ hx.pos]
  have hxo' := Nat.odd_iff.mp hxo
  have hz2 := Nat.even_iff.mp hze
  have hk0 : 0 < k := hk.symm ▸ Nat.mul_pos (Nat.mul_pos (by decide) hx.pos) hz
  have hk4 : k%4=0 := by
    rw [hk,mul_comm 2,mul_assoc,Nat.mul_mod,show 2*z%4=0 by omega]
    simp
  have hb4 : b%4=1 := by
    have ht : (2*z*(k-1))%4=0 := by
      rw [Nat.mul_mod,show 2*z%4=0 by omega]
      simp
    omega
  constructor
  · intro p _ hd hv hn
    have h : ¬p ∣ x*(2*z-1)/p := by
      rw [mul_comm x,Nat.mul_div_assoc _ hd,(Fact.out : p.Prime).dvd_mul]
      exact not_or.mpr ⟨hn,hv⟩
    have ht := (stack hk hz hb4 E p (dvd_mul_of_dvd_left hd _) h).2
    have hpk : (k:ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (by rw [hk]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
    have he : (b:ZMod p) = 1 - 2*z := by
      rw [hb,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hk0,hpk]
      push_cast
      ring
    rwa [he] at ht
  · intro p _ hd hv hn
    by_cases hp2 : p = 2
    · subst p
      generalize -(if x%4=3 then (1:ZMod 2) else -1) * x = y
      exact ⟨y,by fin_cases y <;> rfl⟩
    have hp := (Fact.out : p.Prime)
    have h2 : ¬p ∣ 2 := fun h =>
      hp2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one)
    have hu : ¬p ∣ (2*x)*(z/p) :=
      fun h => (hp.dvd_mul.mp h).elim (fun hh => (hp.dvd_mul.mp hh).elim h2 hn) hv
    have hpu : p*((2*x)*(z/p)) = k := by rw [mul_left_comm,Nat.mul_div_cancel' hd,hk]
    have hkq : (k*(k-1))%4 = 0 := by rw [Nat.mul_mod,hk4]; simp
    let h := (k*(k-1)+x+b)/2
    have hs : (-1:ZMod p)^h = (if x%4=3 then 1 else -1) := by
      split
      · exact (Nat.even_iff.mpr (by unfold h; omega : h%2=0)).neg_one_pow
      · exact (Nat.odd_iff.mpr (by unfold h; omega : h%2=1)).neg_one_pow
    have hr := E.residue p ((2*x)*(z/p):ℕ) h (by unfold h; change k*(k-1)+x+b=_; omega)
      (by exact_mod_cast hpu) (by rwa [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff])
    have hx' : (x:ZMod p) ≠ 0 := by rwa [ne_eq,ZMod.natCast_eq_zero_iff]
    have ht : IsSquare ((-1:ZMod p)^h * (-(x:ZMod p))^b) := hr.2 hx'
    obtain ⟨t,htb⟩ := Nat.odd_iff.mpr (by omega : b%2=1)
    rw [hs,htb,pow_succ',← mul_assoc,mul_neg,← neg_mul] at ht
    exact IsSquare.of_mul_right (pow_ne_zero _ (neg_ne_zero.mpr hx')) ht
      ((even_two_mul t).isSquare_pow _)
  · intro p _ hd hv hn
    have h : ¬p ∣ x*(2*z-1)/p := by
      rw [Nat.mul_div_assoc x hd,(Fact.out : p.Prime).dvd_mul]
      exact not_or.mpr ⟨hn,hv⟩
    exact (stack hk hz hb4 E p (dvd_mul_of_dvd_right hd _) h).1

end MooreDensity


