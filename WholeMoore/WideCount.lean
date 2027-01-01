module

public import WideWeight
import all DetCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Counting the deterministic wide sieve

The numerator splits according to whether y is a unit. With a unit
y the determinant fixes v. In the other fibres x has to be a unit
and the determinant fixes u. Combining the two contributions leaves
one bounded character correction in the exact formula.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox
open Finset
open scoped Classical

variable (p : ℕ) [Fact p.Prime]

private theorem unit_card :
    (({y : R p | reduce p y ≠ 0} : Finset _).card:ℝ) = (p:ℝ)^2-p := by
  have hh := card_filter_add_card_filter_not (s := univ) (fun y : R p => reduce p y = 0)
  rw [fibre,card_univ,ZMod.card,add_comm] at hh
  rw [eq_sub_iff_add_eq]
  exact_mod_cast hh

private theorem hit_sum (z : R p) :
    (∑ x : R p, degreeHit p z x) = if reduce p z = 0 then 0 else (p:ℝ) := by
  by_cases hz : reduce p z = 0
  · simp [degreeHit,hz]
  have ht (x : R p) : reduce p (x*z) = 1 ↔ reduce p x = (reduce p z)⁻¹ := by
    rw [map_mul]
    rw [← one_div,eq_div_iff hz]
  simp only [degreeHit,ht,sum_boole,fibre,ite_eq_right hz]

private theorem hit_total (y : R p) (hy : reduce p y ≠ 0) (c : ℝ) :
    (∑ u : R p, (1-divOne p u*c)/2 * (∑ x : R p, degreeHit p (u+y) x)) =
      ((p:ℝ)^2-p)*p/2 - ((p:ℝ)-1)*c*p/2 := by
  let F (z : R p) : ℝ := if reduce p z = 0 then 0 else (p:ℝ)
  have hf : (∑ u : R p, F (u+y)) = ((p:ℝ)^2-p)*p := by
    apply (Equiv.sum_comp (Equiv.addRight y) F).trans
    have hh (z : R p) : F z = if reduce p z ≠ 0 then (p:ℝ) else 0 := by
      unfold F
      by_cases hz : reduce p z = 0 <;> simp [hz]
    simp only [hh]
    rw [← sum_filter,sum_const,nsmul_eq_mul,unit_card]
  have he (u : R p) :
      (1-divOne p u*c)/2 * (∑ x : R p, degreeHit p (u+y) x) =
        F (u+y)/2 - divOne p u*c*p/2 := by
    rw [hit_sum]
    change (1-divOne p u*c)/2 * F (u+y) = _
    by_cases hu : exactP p u
    · have hh : F (u+y) = (p:ℝ) := by simp [F,hu.1,hy]
      rw [hh]
      ring
    · rw [divOne,ite_eq_right hu]
      ring
  simp only [he,sum_sub_distrib]
  simp only [div_eq_mul_inv,← sum_mul,hf,sum_one]
  rw [Nat.cast_sub (show 1 ≤ p from (Fact.out : p.Prime).pos),Nat.cast_one]

private theorem raw_total (e n : ℤ) (hp : p ≠ 2)
    (he : (e:ZMod p) ≠ 0) (hn : (n:ZMod p) ≠ 0)
    (y : R p) (hy : reduce p y ≠ 0) :
    (∑ u : R p, ∑ x : R p, raw p e n u y x) =
      3*((p:ℝ)-1)^2*p/2 := by
  have hpos := (Fact.out : p.Prime).pos
  have h : (2:ℝ)*(((p-1)/2:ℕ):ℝ) = (p:ℝ)-1 := by
    rw [show (p:ℝ)-1 = ↑(p-1:ℕ) by rw [Nat.cast_sub hpos,Nat.cast_one]]
    have ho := (Fact.out : p.Prime).odd_of_ne_two hp
    obtain ⟨m,hm⟩ := ho
    exact_mod_cast (show 2*((p-1)/2) = p-1 by omega)
  rw [sum_raw p e n hp he hn y hy,Nat.cast_mul,Nat.cast_sub hpos,Nat.cast_one,
    show (((p-1)/2:ℕ):ℝ) = ((p:ℝ)-1)/2 by linarith]
  ring

private theorem unit_total (e n : ℤ) (hp : p ≠ 2)
    (he : (e:ZMod p) ≠ 0) (hn : (n:ZMod p) ≠ 0)
    (y : R p) (hy : reduce p y ≠ 0) :
    (∑ u : R p, ∑ v : R p, ∑ x : R p, wideWeight e n p u y v x) =
      (p:ℝ)*(p-1)*(9*p-7+wideChar p e*(wideChar p n-1))/4 := by
  have hv (u : R p) :
      (∑ v : R p, ∑ x : R p, wideWeight e n p u y v x) = ∑ x : R p, wideRaw e n p u y x := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => wide_v_sum e n p u y x hy
  simp only [hv,wideRaw_split e n p hn,sum_add_distrib]
  rw [raw_total p e n hp he hn y hy]
  have ha (u : R p) :
      (∑ x : R p, divOne p x * wideExtra p e n (reduce p y) (reduce p u)) =
      ((p:ℝ)-1)*wideExtra p e n (reduce p y) (reduce p u) := by
    rw [← sum_mul,sum_one,Nat.cast_sub (Fact.out : p.Prime).pos,Nat.cast_one]
  simp only [ha,← mul_sum]
  rw [wideExtra_lift p e n he hn hp _ hy,hit_total p y hy]
  ring

private theorem nonunit_total (e n : ℤ) (y : R p) (hy : reduce p y = 0) :
    (∑ u : R p, ∑ v : R p, ∑ x : R p, wideWeight e n p u y v x) =
      (p:ℝ)^2*((p:ℝ)^2-p)/2 := by
  have hv (v x : R p) :
      (∑ u : R p, wideWeight e n p u y v x) = if reduce p x ≠ 0 then (1:ℝ)/2 else 0 := by
    rw [wide_u_sum e n p y v x hy]
    by_cases hx : reduce p x = 0 <;> simp [hx]
  rw [sum_comm]
  have hs (v : R p) : (∑ u : R p, ∑ x : R p, wideWeight e n p u y v x) =
      ((p:ℝ)^2-p)*(1/2) := by
    rw [sum_comm]
    simp only [hv]
    rw [← sum_filter,sum_const,nsmul_eq_mul,unit_card]
  simp only [hs,sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_pow]
  ring

theorem wideDensity_exact (e n : ℤ) (hp : p ≠ 2)
    (he : (e:ZMod p) ≠ 0) (hn : (n:ZMod p) ≠ 0) :
    wideDensity e n p =
      ((p:ℝ)-1)*((p-1)*(9*p-7+wideChar p e*(wideChar p n-1))+2*p^2)/(4*p^4) := by
  let A := (p:ℝ)^2*((p:ℝ)^2-p)/2
  let B := (p:ℝ)*(p-1)*(9*p-7+wideChar p e*(wideChar p n-1))/4
  have hh (y : R p) :
      (∑ u : R p, ∑ v : R p, ∑ x : R p, wideWeight e n p u y v x) =
      if reduce p y = 0 then A else B := by
    split
    · exact nonunit_total p e n y (by assumption)
    · exact unit_total p e n hp he hn y (by assumption)
  have hpr : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold wideDensity
  rw [sum_comm]
  simp only [hh]
  rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,fibre,unit_card]
  unfold A B
  field_simp
  ring

private theorem density_algebra (v c : ℝ) (hv : 11 ≤ v) (hc : -2 ≤ c ∧ c ≤ 2) :
    let D := (v-1)*((v-1)*(9*v-7+c)+2*v^2)/(4*v^4)
    11/(4*v) - 20/v^2 ≤ D ∧ D ≤ 3/v ∧ 0 ≤ D ∧ D ≤ 1/2 := by
  intro D
  have hv₀ : 0 < v := by linarith
  have sq₁ := sq_nonneg (v-1)
  have sq₂ : 11*v ≤ v^2 := by nlinarith
  have lo : 11/(4*v) - 20/v^2 ≤ D := by
    unfold D
    field_simp
    linarith [mul_le_mul_of_nonneg_right hc.1 sq₁]
  have hi : D ≤ 3/v := by
    unfold D
    field_simp
    linarith [mul_le_mul_of_nonneg_right hc.2 sq₁,show 0 ≤ v^3 by positivity]
  refine ⟨lo,hi,le_trans ?_ lo,hi.trans ?_⟩ <;> field_simp <;> linarith

theorem wideDensity_bounds (e n : ℤ) (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p)
    (he : e=1 ∨ e= -1) (hn : n=1 ∨ n= -1) :
    11/(4*(p:ℝ)) - 20/(p:ℝ)^2 ≤ wideDensity e n p ∧
      wideDensity e n p ≤ 3/(p:ℝ) ∧ 0 ≤ wideDensity e n p ∧ wideDensity e n p ≤ 1/2 := by
  have he' : (e:ZMod p) ≠ 0 := by rcases he with rfl|rfl <;> simp
  have hn' : (n:ZMod p) ≠ 0 := by rcases hn with rfl|rfl <;> simp
  rw [wideDensity_exact p e n (by omega) he' hn']
  apply density_algebra _ _ (by exact_mod_cast hp)
  rcases wideChar_sign p he' with h|h <;>
    rcases wideChar_sign p hn' with k|k <;> norm_num [h,k]

end MooreDensity.DetBox
end
