module

public import DetDefs
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Counting a single cell and the disjoint union at fixed y

We use the elementary quadratic-character count, as in OddCells.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox

open Finset
open scoped Classical

variable (p : ℕ) [Fact p.Prime]

private theorem fibre (u : ZMod p) : ({a : R p | reduce p a = u} : Finset _).card = p := by
  have sur : Function.Surjective (reduce p) := ZMod.castHom_surjective _
  have eq (v : ZMod p) :
      ({a : R p | reduce p a = v} : Finset _).card =
      ({a : R p | reduce p a = u} : Finset _).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range (reduce p) (sur v) (sur u)
  have he := sum_card_fiberwise_eq_card_filter univ univ (reduce p)
  simp only [eq,sum_const,card_univ,ZMod.card,smul_eq_mul,mem_univ,filter_true] at he
  exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (by rw [he,pow_two])

private theorem lower_bad (hp2 : p ≠ 2) (c : ZMod p) (hc : c ≠ 0) :
    ({u : ZMod p | ¬IsSquare (c*u)} : Finset _).card = (p-1)/2 := by
  let χ := quadraticChar (ZMod p)
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ringChar.eq (ZMod p) p]
    exact hp2
  have hzero : ∑ u : ZMod p, χ (c*u) = 0 :=
    (Equiv.sum_comp (Equiv.mulLeft₀ c hc) χ).trans (quadraticChar_sum_zero hchar)
  have ht (u : ZMod p) : 2*(if ¬IsSquare (c*u) then (1:ℤ) else 0) =
      1 - χ (c*u) - (if u=0 then 1 else 0) := by
    by_cases hu : u=0
    · simp [hu,χ,IsSquare.zero]
    have hcu := mul_ne_zero hc hu
    by_cases hs : IsSquare (c*u)
    · rw [ite_eq_right (not_not.mpr hs),ite_eq_right hu,show χ (c*u) = 1 from
        (quadraticChar_one_iff_isSquare hcu).mpr hs]
      decide
    · rw [ite_eq_left hs,ite_eq_right hu,show χ (c*u) = -1 from
        quadraticChar_neg_one_iff_not_isSquare.mpr hs]
      decide
  have he := Finset.sum_congr (s₁ := (univ : Finset (ZMod p))) rfl (fun i _ => ht i)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib,hzero,
    Finset.sum_boole] at he
  have h₁ : (2:ℤ)*({u : ZMod p | ¬IsSquare (c*u)} : Finset _).card = p-1 := by
    simpa [ZMod.card] using he
  omega

def divOne (x : R p) : ℝ := if exactP p x then 1 else 0
def nonres (c : ZMod p) (x : R p) : ℝ := if ¬IsSquare (c * reduce p x) then 1 else 0

private theorem sum_one : (∑ x : R p, divOne p x) = ((p-1:ℕ):ℝ) := by
  have h : ({x : R p | exactP p x} : Finset _) =
      ({x : R p | reduce p x = 0} : Finset _).erase 0 := by
    ext x
    simp only [mem_erase,mem_filter,mem_univ,true_and,exactP,and_comm]
  unfold divOne
  rw [sum_boole,h,card_erase_of_mem (by simp),fibre]

private theorem sum_nonres (hp2 : p ≠ 2) (c : ZMod p) (hc : c ≠ 0) :
    (∑ x : R p, nonres p c x) = ((((p-1)/2)*p:ℕ):ℝ) := by
  let S := ({u : ZMod p | ¬IsSquare (c*u)} : Finset _)
  have he := sum_card_fiberwise_eq_card_filter univ S (reduce p)
  have hs : S.card = (p-1)/2 := lower_bad p hp2 c hc
  rw [show (∑ i ∈ S, ({a : R p | reduce p a = i} : Finset _).card) = (p-1)/2*p by
    simp only [fibre,sum_const,smul_eq_mul,hs]] at he
  unfold nonres
  rw [sum_boole]
  simpa only [S,mem_filter,mem_univ,true_and] using congrArg (fun n : ℕ => (n:ℝ)) he.symm


variable (e n : ℤ)

def raw (u y x : R p) : ℝ := if fails e n p u y x then 1 else 0

private theorem split_raw (u y x : R p) :
    raw p e n u y x =
      divOne p u * nonres p (-(n:ZMod p)*reduce p y) x +
      divOne p x * nonres p ((e:ZMod p)*reduce p y) (u+y) +
      divOne p (u+y) * nonres p (-(e:ZMod p)*reduce p y) x := by
  let A := exactP p u ∧ ¬IsSquare (-(n:ZMod p)*reduce p y*reduce p x)
  let B := exactP p x ∧ ¬IsSquare ((e:ZMod p)*reduce p y*reduce p (u+y))
  let C := exactP p (u+y) ∧ ¬IsSquare (-(e:ZMod p)*reduce p y*reduce p x)
  have hAB : A → ¬ B := by
    rintro ⟨_,h⟩ ⟨⟨h',_⟩,_⟩
    exact h (by rw [h',mul_zero]; exact IsSquare.zero)
  have hBC : B → ¬ C := by
    rintro ⟨_,h⟩ ⟨⟨h',_⟩,_⟩
    exact h (by rw [h',mul_zero]; exact IsSquare.zero)
  have hAC : A → ¬ C := by
    rintro ⟨⟨h,_⟩,hx⟩ ⟨⟨h',_⟩,_⟩
    rw [map_add,h,zero_add] at h'
    exact hx (by rw [h',mul_zero,zero_mul]; exact IsSquare.zero)
  have prod (P Q : Prop) [Decidable P] [Decidable Q] :
      (if P then (1:ℝ) else 0)*(if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
    split_ifs <;> simp_all
  unfold raw divOne nonres
  rw [prod,prod,prod]
  have hf : fails e n p u y x ↔ A ∨ B ∨ C := by
    unfold A B C fails
    rw [map_add,mul_right_comm (-(n:ZMod p)),mul_right_comm (-(e:ZMod p))]
  rw [if_congr hf rfl rfl]
  change (if A ∨ B ∨ C then (1:ℝ) else 0) = (if A then 1 else 0) +
    (if B then 1 else 0) + (if C then 1 else 0)
  by_cases ha : A
  · simp [ha, hAB ha, hAC ha]
  by_cases hb : B
  · simp [ha,hb,hBC hb]
  simp [ha,hb]

private theorem sum_raw (hp2 : p ≠ 2) (he : (e:ZMod p) ≠ 0) (hn : (n:ZMod p) ≠ 0)
    (y : R p) (hy : reduce p y ≠ 0) :
    (∑ u : R p, ∑ x : R p, raw p e n u y x) =
      3*((p-1:ℕ):ℝ)*((((p-1)/2)*p:ℕ):ℝ) := by
  have h₁ := sum_nonres p hp2 _ (mul_ne_zero (neg_ne_zero.mpr hn) hy)
  have h₂ := sum_nonres p hp2 _ (mul_ne_zero he hy)
  have h₃ := sum_nonres p hp2 _ (mul_ne_zero (neg_ne_zero.mpr he) hy)
  have shift (F : R p → ℝ) : (∑ u : R p, F (u+y)) = ∑ u, F u :=
    Equiv.sum_comp (Equiv.addRight y) F
  simp only [split_raw,sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    h₁,h₃,sum_one,shift,h₂]
  ring

private theorem v_sum (u y x : R p) :
    (∑ v : R p, weight e n p u y v x) = raw p e n u y x := by
  by_cases hy : reduce p y = 0
  · have hn : ¬ fails e n p u y x := by simp [fails,hy,IsSquare.zero]
    simp [weight,raw,hn]
  have hunit : IsUnit y := by
    have h : ¬ p ∣ y.val := by
      intro hd
      have he := (ZMod.natCast_eq_zero_iff y.val p).mpr hd
      apply hy
      rw [← ZMod.natCast_zmod_val y,map_natCast,he]
    have hp := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr h
    have hu := (ZMod.isUnit_iff_coprime y.val (p^2)).mpr (hp.symm.pow_right 2)
    rwa [ZMod.natCast_zmod_val] at hu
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
  rw [sum_eq_single v₀]
  · simp only [weight,he,true_and,raw]
  · exact fun v _ h => ite_eq_right (fun h' => h ((he v).mp h'.1))
  · simp

private theorem sum_y (hp2 : p ≠ 2) (he : (e:ZMod p) ≠ 0) (hn : (n:ZMod p) ≠ 0)
    (y : R p) :
    (∑ u : R p, ∑ v : R p, ∑ x : R p, weight e n p u y v x) =
      if reduce p y ≠ 0 then 3*((p-1:ℕ):ℝ)*((((p-1)/2)*p:ℕ):ℝ) else 0 := by
  by_cases hy : reduce p y = 0
  · have hh (u x : R p) : ¬ fails e n p u y x := by simp [fails,hy,IsSquare.zero]
    simp [weight,hh,hy]
  rw [ite_eq_left hy,← sum_raw p e n hp2 he hn y hy]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  simp only [v_sum]

theorem weight_sum (hp2 : p ≠ 2) (he : (e:ZMod p) ≠ 0) (hn : (n:ZMod p) ≠ 0) :
    (∑ u : R p, ∑ y : R p, ∑ v : R p, ∑ x : R p, weight e n p u y v x) =
      ((p^2 : ℕ):ℝ)^3 * badDensity p := by
  have hcard : ({y : R p | reduce p y ≠ 0} : Finset _).card + p = p^2 := by
    have hh := card_filter_add_card_filter_not (s := univ) (fun y : R p => reduce p y = 0)
    rw [fibre,card_univ,ZMod.card,add_comm] at hh
    exact hh
  have hp := (Fact.out : p.Prime).pos
  have hpr : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have heq : 2*((p-1)/2) = p-1 := by
    have ho := (Fact.out : p.Prime).odd_of_ne_two hp2
    obtain ⟨m,hm⟩ := ho
    omega
  rw [sum_comm]
  simp only [sum_y p e n hp2 he hn]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hcard' : (({y : R p | reduce p y ≠ 0} : Finset _).card:ℝ) = (p:ℝ)^2-p := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hcard
  have heq' : (2:ℝ)*(((p-1)/2:ℕ):ℝ) = ((p-1:ℕ):ℝ) := by exact_mod_cast heq
  rw [hcard',Nat.cast_mul,← heq',Nat.cast_pow,badDensity]
  have hdiv : (((p-1)/2:ℕ):ℝ) = ((p:ℝ)-1)/2 := by
    rw [eq_div_iff (by norm_num),mul_comm,heq',Nat.cast_sub hp,Nat.cast_one]
  rw [hdiv]
  field_simp

end MooreDensity.DetBox
