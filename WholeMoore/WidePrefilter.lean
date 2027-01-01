module

public import WideCount
import all DetCount
import all WideCharacter
import Mathlib.Tactic.Linarith

/-!
# Prefilter at primes dividing the fixed x exactly once

Both middle square tests depend only on the reduction of u. For fixed
nonzero y, the two residue parameters give exactly p copies of each u.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox
open Finset
open scoped Classical

def middlePass (e n : ℤ) (p : ℕ) (u y : ZMod p) : Prop :=
  IsSquare ((n:ZMod p)*u*y) ∧ IsSquare ((e:ZMod p)*y*(u+y))

def passBit (e n : ℤ) (p : ℕ) (u y : ZMod p) : ℝ :=
  if middlePass e n p u y then 1 else 0

def prePairs (e n : ℤ) (p : ℕ) [Fact p.Prime] (u y v : ZMod p) :=
  (univ : Finset (ZMod p × ZMod p)).filter
    (fun z => middlePass e n p (u+z.1*y+z.2*v) y)

variable (e n : ℤ) (p : ℕ) [Fact p.Prime]

private theorem sum_pass_aux (hp : p ≠ 2) (he : (e:ZMod p) ≠ 0)
    (hn : (n:ZMod p) ≠ 0) (y : ZMod p) (hy : y ≠ 0) :
    (∑ u : ZMod p, passBit e n p u y) =
      ((p:ℝ)+2-wideChar p n*wideChar p e+wideChar p e+wideChar p (-(n:ZMod p)))/4 := by
  have hs (u : ZMod p) : passBit e n p u y =
      1 - (if ¬IsSquare ((e:ZMod p)*y*(u+y)) then (1:ℝ) else 0) -
          wideExtra p e n y u := by
    unfold passBit middlePass wideExtra
    by_cases h : IsSquare ((e:ZMod p)*y*(u+y)) <;>
      by_cases h' : IsSquare ((n:ZMod p)*u*y) <;> norm_num [h,h']
  have hf : (∑ u : ZMod p, if ¬IsSquare ((e:ZMod p)*y*(u+y)) then (1:ℝ) else 0) =
      ((p:ℝ)-1)/2 := by
    apply (Equiv.sum_comp (Equiv.addRight y)
      (fun z : ZMod p => if ¬IsSquare ((e:ZMod p)*y*z) then (1:ℝ) else 0)).trans
    rw [sum_boole,lower_bad p hp _ (mul_ne_zero he hy)]
    rw [eq_div_iff (by norm_num),show (p:ℝ)-1 = ↑(p-1:ℕ) by
        rw [Nat.cast_sub (Fact.out : p.Prime).pos,Nat.cast_one]]
    obtain ⟨m,hm⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
    exact_mod_cast (show (p-1)/2*2=p-1 by omega)
  have hx : (∑ u : ZMod p, wideExtra p e n y u) = ∑ r, wideExtra p e n 1 r := by
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ y hy) (wideExtra p e n y)]
    exact sum_congr rfl fun r _ => wideExtra_shift p e n y hy r
  simp only [hs,sum_sub_distrib,hf,hx,wideExtra_sum p e n he hn hp,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  ring

theorem prePairs_exact (hp : p ≠ 2) (he : (e:ZMod p) ≠ 0)
    (hn : (n:ZMod p) ≠ 0) (u y v : ZMod p) (hy : y ≠ 0) :
    ((prePairs e n p u y v).card:ℝ) =
      (p:ℝ)*(((p:ℝ)+2-wideChar p n*wideChar p e+
        wideChar p e+wideChar p (-(n:ZMod p)))/4) := by
  have ht (l : ZMod p) :
      (∑ j : ZMod p, passBit e n p (u+j*y+l*v) y) = ∑ z, passBit e n p z y :=
    Equiv.sum_comp (((Equiv.mulRight₀ y hy).trans (Equiv.addLeft u)).trans
      (Equiv.addRight (l*v))) (fun z => passBit e n p z y)
  unfold prePairs
  rw [← sum_boole, Fintype.sum_prod_type, sum_comm]
  change (∑ l : ZMod p, ∑ j : ZMod p, passBit e n p (u+j*y+l*v) y) = _
  simp only [ht,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_pass_aux e n p hp he hn y hy]

theorem prePairs_bound (hp : p ≠ 2) (he : e=1 ∨ e= -1) (hn : n=1 ∨ n= -1)
    (u y v : ZMod p) (hy : y ≠ 0) :
    ((prePairs e n p u y v).card:ℝ) ≤ (p:ℝ)^2*(1/4+2/(p:ℝ)) := by
  have he' : (e:ZMod p) ≠ 0 := by rcases he with rfl|rfl <;> simp
  have hn' : (n:ZMod p) ≠ 0 := by rcases hn with rfl|rfl <;> simp
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [prePairs_exact e n p hp he' hn' u y v hy]
  rw [show (p:ℝ)^2*(1/4+2/(p:ℝ)) = (p:ℝ)*(((p:ℝ)+8)/4) by field_simp; ring]
  apply mul_le_mul_of_nonneg_left _ hp'.le
  rcases wideChar_sign p he' with h|h <;> rcases wideChar_sign p hn' with k|k <;>
    rcases wideChar_sign p (neg_ne_zero.mpr hn') with t|t <;> rw [h,k,t] <;> linarith

end MooreDensity.DetBox
end

