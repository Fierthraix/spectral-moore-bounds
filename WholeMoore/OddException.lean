module
public import TestsOnly
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring

/-!
# Constraints on odd class sizes in twice-odd degrees

Write k = 2xz. For odd x and z, an exceptional class size x entails
quadratic character conditions at primes of x, z and 2z−1.
-/

@[expose] public section
namespace MooreDensity
open SharpMoore.General

structure OddConditions (x z : ℕ) : Prop where
  left (p : ℕ) [Fact p.Prime] (hp : p ∣ x) :
    IsSquare ((if x%4=3 then (1:ZMod p) else -1) * 2 * z)
  right (p : ℕ) [Fact p.Prime] (hp : p ∣ z) :
    IsSquare (-(if x%4=3 then (1:ZMod p) else -1) * x)
  quot (p : ℕ) [Fact p.Prime] (hd : p ∣ 2*z-1) (hv : ¬ p ∣ (2*z-1)/p) (hn : ¬p ∣ x) :
    IsSquare (-(x:ZMod p))

variable {k x z b : ℕ}

private theorem main_tests (hk : k=2*x*z) (hxo : Odd x) (hzo : Odd z)
    (hb : b=2*z*(k-1)+1) (hb4 : b%4=3)
    (E : Tests k x b) (p : ℕ) [Fact p.Prime] (hd : p ∣ x*z) (huv : ¬p ∣ x*z/p) :
    IsSquare ((if x%4=3 then (1:ZMod p) else -1) * 2 * z) ∧
    (¬p ∣ x → IsSquare (-(if x%4=3 then (1:ZMod p) else -1) * x)) := by
  have hp := (Fact.out : p.Prime)
  have ho := Nat.odd_iff.mp (hxo.mul hzo)
  have hx2 := Nat.odd_iff.mp hxo
  have hp2 : ¬p ∣ 2 := by
    intro h
    have h2 := ((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one
    rw [h2] at hd
    omega
  have hu : ¬p ∣ 2*(x*z/p) := fun h => (hp.dvd_mul.mp h).elim hp2 huv
  have hpu : p*(2*(x*z/p)) = k := by rw [mul_left_comm,Nat.mul_div_cancel' hd,hk,mul_assoc]
  have hpk : (k:ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ⟨_,hpu.symm⟩
  have hk2 : k%4=2 := by rw [hk,mul_assoc]; omega
  have hkq : (k*(k-1))%4 = 2 := by
    rw [Nat.mul_mod,hk2,show (k-1)%4=1 by omega]
  let h := (k*(k-1)+x+b)/2
  have hs' : (-1:ZMod p)^h = (if x%4=3 then 1 else -1) := by
    split
    · exact (Nat.even_iff.mpr (by unfold h; omega : h%2=0)).neg_one_pow
    · exact (Nat.odd_iff.mpr (by unfold h; omega : h%2=1)).neg_one_pow
  have hr := E.residue p (2*(x*z/p):ℕ) h (by unfold h; omega) (by exact_mod_cast hpu)
    (by rwa [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff])
  rw [hs'] at hr
  constructor
  · have h1 : 1-(b:ZMod p) = 2*z := by
      rw [hb,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),hpk]
      push_cast
      ring
    rw [mul_assoc,← h1]
    exact hr.1
  · intro hn
    have hx : (x:ZMod p) ≠ 0 := by rwa [ne_eq,ZMod.natCast_eq_zero_iff]
    have ht := hr.2 hx
    obtain ⟨t,htb⟩ := Nat.odd_iff.mpr (by omega : b%2=1)
    rw [htb,pow_succ',← mul_assoc,mul_neg,← neg_mul] at ht
    exact IsSquare.of_mul_right (pow_ne_zero _ (neg_ne_zero.mpr hx)) ht
      ((even_two_mul t).isSquare_pow _)

private theorem reduced_test (hk : k=2*x*z) (hzo : Odd z) (hb4 : b%4=3)
    (E : Tests k x b) (p : ℕ) [Fact p.Prime] (hd : p ∣ 2*z-1)
    (hv : ¬p ∣ (2*z-1)/p) (hn : ¬p ∣ x) : IsSquare (-(x:ZMod p)) := by
  have hp := (Fact.out : p.Prime)
  have hu : ¬p ∣ x*((2*z-1)/p) := fun h => (hp.dvd_mul.mp h).elim hn hv
  have he : p*(x*((2*z-1)/p)) = k-x := by
    rw [mul_left_comm,Nat.mul_div_cancel' hd,Nat.mul_sub,mul_one,hk,mul_left_comm x 2,
      mul_assoc]
  have hz := Nat.odd_iff.mp hzo
  have hle : x ≤ k := by
    rw [hk,mul_comm 2,mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have ht := (E.quotient_stack p (x*((2*z-1)/p):ℕ) ((b+1)/2) (by omega)
    (by rw [← Nat.cast_sub hle]; exact_mod_cast he)
    (by rwa [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff])).1
  have he' : Even ((b+1)/2) := Nat.even_iff.mpr (by omega)
  rwa [he'.neg_one_pow,one_mul] at ht

/-- Necessary local tests without a squarefreeness hypothesis. -/
structure OddLocal (x z : ℕ) : Prop where
  left (p : ℕ) [Fact p.Prime] (hd : p ∣ x) (hv : ¬p ∣ x/p) (hn : ¬p ∣ z) :
    IsSquare ((if x%4=3 then (1:ZMod p) else -1) * 2 * z)
  right (p : ℕ) [Fact p.Prime] (hd : p ∣ z) (hv : ¬p ∣ z/p) (hn : ¬p ∣ x) :
    IsSquare (-(if x%4=3 then (1:ZMod p) else -1) * x)
  quot (p : ℕ) [Fact p.Prime] (hd : p ∣ 2*z-1) (hv : ¬ p ∣ (2*z-1)/p) (hn : ¬p ∣ x) :
    IsSquare (-(x:ZMod p))

theorem odd_local (hk : k=2*x*z) (hx : 1<x) (hxo : Odd x) (hzo : Odd z)
    (E : Tests k x (k*(k-1)/x+1)) : OddLocal x z := by
  let b := k*(k-1)/x+1
  have hb : b=2*z*(k-1)+1 := by
    unfold b
    rw [show k*(k-1)=x*(2*z*(k-1)) by rw [hk];ring,Nat.mul_div_cancel_left _ hx.pos]
  have hb4 : b%4=3 := by
    have ho := Nat.odd_iff.mp (hxo.mul hzo)
    have hz := Nat.odd_iff.mp hzo
    have hk2 : k%4=2 := by rw [hk,mul_assoc]; omega
    have ht : (2*z*(k-1))%4=2 := by
      rw [Nat.mul_mod,show 2*z%4=2 by omega,show (k-1)%4=1 by omega]
    omega
  constructor
  · intro p _ hd hv hn
    have h : ¬p ∣ x*z/p := by
      rw [mul_comm x z,Nat.mul_div_assoc z hd,(Fact.out : p.Prime).dvd_mul]
      exact not_or.mpr ⟨hn,hv⟩
    exact (main_tests hk hxo hzo hb hb4 E p (dvd_mul_of_dvd_left hd _) h).1
  · intro p _ hd hv hn
    have h : ¬p ∣ x*z/p := by
      rw [Nat.mul_div_assoc x hd,(Fact.out : p.Prime).dvd_mul]
      exact not_or.mpr ⟨hn,hv⟩
    exact (main_tests hk hxo hzo hb hb4 E p (dvd_mul_of_dvd_right hd _) h).2 hn
  · exact reduced_test hk hzo hb4 E

/-- For a squarefree product the exact divisibility hypotheses are automatic. -/
theorem odd_tests (hk : k=2*x*z) (hx : 1<x) (hxo : Odd x) (hzo : Odd z)
    (hs : Squarefree (x*z)) (E : Tests k x (k*(k-1)/x+1)) : OddConditions x z := by
  have H := odd_local hk hx hxo hzo E
  have hn (p : ℕ) [Fact p.Prime] : ¬p*p ∣ x*z :=
    Nat.squarefree_iff_prime_squarefree.mp hs p (Fact.out : p.Prime)
  constructor
  · intro p _ hd
    exact H.left p hd (fun h => hn p (dvd_mul_of_dvd_left
      ((Nat.dvd_div_iff_mul_dvd hd).mp h) _)) (fun h => hn p (mul_dvd_mul hd h))
  · intro p _ hd
    exact H.right p hd (fun h => hn p (dvd_mul_of_dvd_right
      ((Nat.dvd_div_iff_mul_dvd hd).mp h) _)) (fun h => hn p (mul_dvd_mul h hd))
  · exact H.quot

end MooreDensity
