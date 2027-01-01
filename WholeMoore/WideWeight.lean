module

public import WideCharacter
import all DetCount

/-!
# Deterministic weight for the simultaneous local restrictions

A mandatory failure has weight one. A degree with k-1 divisible by p
and no mandatory failure carries weight one half. Only the first
failure can meet this latter locus, where xy = 1 modulo p.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox
open Finset
open scoped Classical

def wideFails (e n : ℤ) (p : ℕ) (u y x : R p) : Prop :=
  fails e n p u y x ∨ (exactP p x ∧ ¬IsSquare ((n:ZMod p)*reduce p u*reduce p y))

def wideRaw (e n : ℤ) (p : ℕ) (u y x : R p) : ℝ :=
  if wideFails e n p u y x then 1
  else if reduce p (x*(u+y)) = 1 then 1/2 else 0

def wideWeight (e n : ℤ) (p : ℕ) (u y v x : R p) : ℝ :=
  if u*x-v*y = 1 then wideRaw e n p u y x else 0

def wideDensity (e n : ℤ) (p : ℕ) [Fact p.Prime] : ℝ :=
  (∑ u : R p, ∑ y : R p, ∑ v : R p, ∑ x : R p, wideWeight e n p u y v x)/(p:ℝ)^6

theorem wideWeight_range (e n : ℤ) (p : ℕ) (u y v x : R p) :
    0 ≤ wideWeight e n p u y v x ∧ wideWeight e n p u y v x ≤ 1 := by
  unfold wideWeight wideRaw
  split_ifs <;> norm_num

variable (e n : ℤ) (p : ℕ) [Fact p.Prime]

def degreeHit (z x : R p) : ℝ := if reduce p (x*z)=1 then 1 else 0

private theorem hard_split (u y x : R p) :
    (if wideFails e n p u y x then (1:ℝ) else 0) = raw p e n u y x +
      divOne p x * wideExtra p e n (reduce p y) (reduce p u) := by
  by_cases hx : exactP p x
  · simp only [wideFails,raw,fails,wideExtra,divOne,hx,hx.1,mul_zero,zero_mul,
      IsSquare.zero,not_true_eq_false,and_false,false_or,or_false,true_and,ite_true,one_mul]
    by_cases h : IsSquare ((e:ZMod p)*reduce p y*(reduce p u+reduce p y)) <;> simp [h]
  · simp [wideFails,raw,divOne,hx]

theorem hit_overlap (hn : (n:ZMod p) ≠ 0) (u y x : R p)
    (h : reduce p (x*(u+y)) = 1) :
    (if wideFails e n p u y x then (1:ℝ) else 0) =
      divOne p u * ((1-wideChar p (-(n:ZMod p)))/2) := by
  rw [map_mul] at h
  have hx : ¬exactP p x := by
    intro hh
    rw [hh.1,zero_mul] at h
    exact zero_ne_one h
  have hs : ¬exactP p (u+y) := by
    intro hh
    rw [hh.1,mul_zero] at h
    exact zero_ne_one h
  simp only [wideFails,fails,hx,hs,false_and,or_false,divOne]
  by_cases hu : exactP p u
  · rw [map_add,hu.1,zero_add] at h
    rw [mul_assoc,h,mul_one,ite_eq_left hu,one_mul]
    simp only [hu,true_and]
    have ht : 2*(if ¬ IsSquare (-(n:ZMod p)) then (1:ℝ) else 0) =
        1 - wideChar p (-(n:ZMod p)) := by
      by_cases hz : IsSquare (-(n:ZMod p))
      · simp [hz,wideChar,(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr hn)).mpr hz]
      · simp [hz,wideChar,quadraticChar_neg_one_iff_not_isSquare.mpr hz]; norm_num
    linarith
  · simp [hu]

theorem wideRaw_split (hn : (n:ZMod p) ≠ 0) (u y x : R p) :
    wideRaw e n p u y x = raw p e n u y x +
      divOne p x * wideExtra p e n (reduce p y) (reduce p u) +
      (1 - divOne p u * ((1-wideChar p (-(n:ZMod p)))/2))/2 * degreeHit p (u+y) x := by
  rw [← hard_split]
  unfold wideRaw degreeHit
  by_cases h : reduce p (x*(u+y)) = 1
  · rw [← hit_overlap e n p hn u y x h,ite_eq_left h,ite_eq_left h]
    split <;> norm_num
  · rw [ite_eq_right h,ite_eq_right h,mul_zero,add_zero]

theorem wideUnit {z : R p} (h : reduce p z ≠ 0) : IsUnit z := by
  have hd : ¬ p ∣ z.val := by
    intro hd
    have he := (ZMod.natCast_eq_zero_iff z.val p).mpr hd
    apply h
    rw [← ZMod.natCast_zmod_val z,map_natCast,he]
  have hp := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hd
  have hu := (ZMod.isUnit_iff_coprime z.val (p^2)).mpr (hp.symm.pow_right 2)
  rwa [ZMod.natCast_zmod_val] at hu

theorem wide_v_sum (u y x : R p) (hy : reduce p y ≠ 0) :
    (∑ v : R p, wideWeight e n p u y v x) = wideRaw e n p u y x := by
  have hunit := wideUnit p hy
  let v₀ := (u*x-1)*y⁻¹
  have hv : v₀*y = u*x-1 := by
    rw [show v₀=(u*x-1)*y⁻¹ from rfl,mul_assoc,mul_comm y⁻¹,ZMod.mul_inv_of_unit y hunit,mul_one]
  have he (v : R p) : u*x-v*y = 1 ↔ v = v₀ := by
    rw [sub_eq_iff_eq_add]
    constructor
    · intro h
      apply hunit.mul_right_cancel
      rw [hv,h,add_comm,add_sub_cancel_right]
    · rintro rfl
      rw [hv,add_comm,sub_add_cancel]
  simp only [wideWeight,he]
  simp

theorem wide_u_sum (y v x : R p) (hy : reduce p y = 0) :
    (∑ u : R p, wideWeight e n p u y v x) = if reduce p x = 0 then 0 else 1/2 := by
  have he (u : R p) (hd : u*x-v*y = 1) : reduce p (x*(u+y)) = 1 := by
    have hh := congrArg (reduce p) hd
    rw [map_sub,map_mul,map_mul,hy,mul_zero,sub_zero,map_one] at hh
    rwa [map_mul,map_add,hy,add_zero,mul_comm]
  by_cases hx : reduce p x = 0
  · have hn (u : R p) : u*x-v*y ≠ 1 := by
      intro hd
      have ht := he u hd
      rw [map_mul,hx,zero_mul] at ht
      exact zero_ne_one ht
    simp [wideWeight,hn,hx]
  have hx' := wideUnit p hx
  let u₀ := (1+v*y)*x⁻¹
  have hu : u₀*x = 1+v*y := by
    rw [show u₀=(1+v*y)*x⁻¹ from rfl,mul_assoc,mul_comm x⁻¹,ZMod.mul_inv_of_unit x hx',mul_one]
  have hu' : u₀*x-v*y=1 := by rw [hu,add_sub_cancel_right]
  have hh (u : R p) : u*x-v*y = 1 ↔ u = u₀ := by
    rw [sub_eq_iff_eq_add,← hu]
    exact ⟨hx'.mul_right_cancel,fun h => by rw [h]⟩
  have hf : ¬wideFails e n p u₀ y x := by simp [wideFails,fails,hy,IsSquare.zero]
  simp only [wideWeight,hh]
  simp only [sum_ite_eq',mem_univ,ite_true,wideRaw,ite_eq_right hf,ite_eq_left (he u₀ hu'),ite_eq_right hx]

end MooreDensity.DetBox
end
