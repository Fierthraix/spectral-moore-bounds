module

public import WidePrefilter
import all DetCount
import all WideCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Conditional means of the wide sieve weight

A fixed unit x lets v,y vary freely, and a fixed unit y lets u,x
vary freely. These two slices have different leading coefficients.
The prefilter for primes dividing x is in WidePrefilter.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox
open Finset
open scoped Classical

def sliceX (e n : ℤ) (p : ℕ) (x v y : R p) : ℝ :=
  wideWeight e n p ((v*y+1)*x⁻¹) y v x

def sliceY (e n : ℤ) (p : ℕ) (y u x : R p) : ℝ :=
  wideWeight e n p u y ((u*x-1)*y⁻¹) x

def densityX (e n : ℤ) (p : ℕ) [Fact p.Prime] (x : R p) : ℝ :=
  (∑ v : R p, ∑ y : R p, sliceX e n p x v y)/(p:ℝ)^4

def densityY (e n : ℤ) (p : ℕ) [Fact p.Prime] (y : R p) : ℝ :=
  (∑ u : R p, ∑ x : R p, sliceY e n p y u x)/(p:ℝ)^4

variable (e n : ℤ) (p : ℕ) [Fact p.Prime]

theorem sliceX_lift (x : R p) (hx : reduce p x ≠ 0) (v y : R p) :
    sliceX e n p x v y = ∑ u : R p, wideWeight e n p u y v x := by
  have hx' := wideUnit p hx
  let u₀ := (v*y+1)*x⁻¹
  have hu : u₀*x = v*y+1 := by
    rw [show u₀=(v*y+1)*x⁻¹ from rfl,mul_assoc,mul_comm x⁻¹,ZMod.mul_inv_of_unit x hx',mul_one]
  have hh (u : R p) : u*x-v*y = 1 ↔ u = u₀ := by
    rw [sub_eq_iff_eq_add,add_comm,← hu]
    exact ⟨hx'.mul_right_cancel,fun h => by rw [h]⟩
  change wideWeight e n p u₀ y v x = _
  simp only [wideWeight,hh,sum_ite_eq',mem_univ,ite_true]

theorem sliceY_lift (y : R p) (hy : reduce p y ≠ 0) (u x : R p) :
    sliceY e n p y u x = ∑ v : R p, wideWeight e n p u y v x := by
  have hy' := wideUnit p hy
  have hv : (u*x-1)*y⁻¹*y = u*x-1 := by
    rw [mul_assoc,mul_comm y⁻¹,ZMod.mul_inv_of_unit y hy',mul_one]
  rw [wide_v_sum e n p u y x hy,sliceY,wideWeight,hv,sub_sub_cancel,ite_eq_left rfl]

theorem densityY_exact (hp : p ≠ 2) (he : (e:ZMod p) ≠ 0)
    (hn : (n:ZMod p) ≠ 0) (y : R p) (hy : reduce p y ≠ 0) :
    densityY e n p y =
      (p:ℝ)*(p-1)*(9*p-7+wideChar p e*(wideChar p n-1))/4/(p:ℝ)^4 := by
  unfold densityY
  rw [← unit_total p e n hp he hn y hy]
  congr 1
  apply sum_congr rfl
  intro u _
  simp only [sliceY_lift e n p y hy]
  rw [sum_comm]

private theorem x_raw_sum (hn : (n:ZMod p) ≠ 0) (x y : R p) (hx : reduce p x ≠ 0) :
    (∑ u : R p, wideRaw e n p u y x) =
      ((p:ℝ)-1)*(nonres p (-(n:ZMod p)*reduce p x) y +
        nonres p (-(e:ZMod p)*reduce p x) y) + (p:ℝ)/2 -
        ((p:ℝ)-1)*((1-wideChar p (-(n:ZMod p)))/4)*degreeHit p x y := by
  let c := (1-wideChar p (-(n:ZMod p)))/4
  have hx₁ : divOne p x = 0 := ite_eq_right (fun h => hx h.1)
  have hs (u : R p) : divOne p u * degreeHit p (u+y) x = divOne p u * degreeHit p x y := by
    by_cases h : exactP p u
    · simp only [degreeHit,map_mul,map_add,h.1,zero_add,mul_comm (reduce p x)]
    · rw [divOne,ite_eq_right h,zero_mul,zero_mul]
  have ht (u : R p) : wideRaw e n p u y x =
      divOne p u * nonres p (-(n:ZMod p)*reduce p x) y +
      divOne p (u+y) * nonres p (-(e:ZMod p)*reduce p x) y +
      degreeHit p x (u+y)*(1/2) - divOne p u * (c*degreeHit p x y) := by
    rw [wideRaw_split e n p hn,split_raw,hx₁,zero_mul,zero_mul,add_zero,add_zero]
    rw [show degreeHit p x (u+y)=degreeHit p (u+y) x by unfold degreeHit; rw [mul_comm]]
    rw [mul_left_comm (divOne p u) c,← hs]
    unfold c nonres
    rw [mul_right_comm (-(n:ZMod p)),mul_right_comm (-(e:ZMod p))]
    ring
  have shift (F : R p → ℝ) : (∑ u : R p, F (u+y)) = ∑ u, F u :=
    Equiv.sum_comp (Equiv.addRight y) F
  simp only [ht,sum_sub_distrib,sum_add_distrib,← sum_mul,shift,sum_one,hit_sum,ite_eq_right hx]
  rw [Nat.cast_sub (Fact.out : p.Prime).pos,Nat.cast_one]
  unfold c
  ring

private theorem x_slice_sum (hn : (n:ZMod p) ≠ 0) (x y : R p) (hx : reduce p x ≠ 0) :
    (∑ v : R p, sliceX e n p x v y) =
      ((p:ℝ)-1)*(nonres p (-(n:ZMod p)*reduce p x) y +
        nonres p (-(e:ZMod p)*reduce p x) y) + (p:ℝ)/2 -
        ((p:ℝ)-1)*((1-wideChar p (-(n:ZMod p)))/4)*degreeHit p x y +
        (if reduce p y = 0 then (p:ℝ)*((p:ℝ)-1)/2 else 0) := by
  simp only [sliceX_lift e n p x hx]
  by_cases hy : reduce p y = 0
  · simp only [wide_u_sum e n p y _ x hy,ite_eq_right hx,sum_const,card_univ,
      ZMod.card,nsmul_eq_mul,Nat.cast_pow,nonres,hy,mul_zero,IsSquare.zero,
      not_true_eq_false,ite_false,ite_true,degreeHit,map_mul,zero_mul,
      zero_ne_one]
    ring
  rw [sum_comm,ite_eq_right hy,add_zero,← x_raw_sum e n p hn x y hx]
  exact sum_congr rfl fun u _ => wide_v_sum e n p u y x hy

theorem densityX_exact (hp : p ≠ 2) (he : (e:ZMod p) ≠ 0)
    (hn : (n:ZMod p) ≠ 0) (x : R p) (hx : reduce p x ≠ 0) :
    densityX e n p x =
      ((p:ℝ)*(p-1)^2 + p^3/2 + p^2*(p-1)/2 -
        (p-1)*((1-wideChar p (-(n:ZMod p)))/4)*p)/(p:ℝ)^4 := by
  have hpos := (Fact.out : p.Prime).pos
  have h : (2:ℝ)*(((p-1)/2:ℕ):ℝ) = (p:ℝ)-1 := by
    rw [show (p:ℝ)-1 = ↑(p-1:ℕ) by rw [Nat.cast_sub hpos,Nat.cast_one]]
    obtain ⟨m,hm⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
    exact_mod_cast (show 2*((p-1)/2) = p-1 by omega)
  unfold densityX
  rw [sum_comm]
  simp only [x_slice_sum e n p hn x _ hx,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,sum_nonres p hp _ (mul_ne_zero (neg_ne_zero.mpr hn) hx),
    sum_nonres p hp _ (mul_ne_zero (neg_ne_zero.mpr he) hx),
    hit_sum, ite_eq_right hx]
  rw [← sum_filter,sum_const,sum_const,card_univ,ZMod.card,nsmul_eq_mul,nsmul_eq_mul,
    fibre,Nat.cast_pow,Nat.cast_mul,show (((p-1)/2:ℕ):ℝ) = ((p:ℝ)-1)/2 by linarith]
  ring

private theorem x_bounds (v t : ℝ) (hv : 11 ≤ v) (ht : t=1 ∨ t= -1) :
    let d := (v*(v-1)^2 + v^3/2 + v^2*(v-1)/2 - (v-1)*((1-t)/4)*v)/v^4
    2/v - 20/v^2 ≤ d ∧ d ≤ 3/v := by
  have h : 0 < v := by linarith
  intro d
  unfold d
  rcases ht with rfl|rfl <;> constructor <;> field_simp <;> nlinarith [pow_pos h 3]

private theorem y_bounds (v t : ℝ) (hv : 11 ≤ v) (ht : -2 ≤ t ∧ t ≤ 2) :
    let d := v*(v-1)*(9*v-7+t)/4/v^4
    9/(4*v) - 20/v^2 ≤ d ∧ d ≤ 3/v := by
  have h : 0 < v := by linarith
  have h1 : 0 ≤ v-1 := by linarith
  intro d
  unfold d
  constructor <;> field_simp <;>
    nlinarith [mul_le_mul_of_nonneg_left ht.1 h1,mul_le_mul_of_nonneg_left ht.2 h1]

theorem densityX_bounds (hp : 11 ≤ p) (he : e=1 ∨ e= -1) (hn : n=1 ∨ n= -1)
    (x : R p) (hx : reduce p x ≠ 0) :
    2/(p:ℝ) - 20/(p:ℝ)^2 ≤ densityX e n p x ∧ densityX e n p x ≤ 3/(p:ℝ) := by
  have he' : (e:ZMod p) ≠ 0 := by rcases he with rfl|rfl <;> simp
  have hn' : (n:ZMod p) ≠ 0 := by rcases hn with rfl|rfl <;> simp
  rw [densityX_exact e n p (by omega) he' hn' x hx]
  exact x_bounds _ _ (by exact_mod_cast hp) (wideChar_sign p (neg_ne_zero.mpr hn'))

theorem densityY_bounds (hp : 11 ≤ p) (he : e=1 ∨ e= -1) (hn : n=1 ∨ n= -1)
    (y : R p) (hy : reduce p y ≠ 0) :
    9/(4*(p:ℝ)) - 20/(p:ℝ)^2 ≤ densityY e n p y ∧ densityY e n p y ≤ 3/(p:ℝ) := by
  have he' : (e:ZMod p) ≠ 0 := by rcases he with rfl|rfl <;> simp
  have hn' : (n:ZMod p) ≠ 0 := by rcases hn with rfl|rfl <;> simp
  rw [densityY_exact e n p (by omega) he' hn' y hy]
  apply y_bounds _ _ (by exact_mod_cast hp)
  rcases wideChar_sign p he' with h|h <;>
    rcases wideChar_sign p hn' with k|k <;> norm_num [h,k]

end MooreDensity.DetBox
end
