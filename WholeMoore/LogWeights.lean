module

public import OddWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Product bound for the determinant-one sieve

The three disjoint forbidden events have equal mass p²(p-1)³/2
in the padded space of p⁶ triples. We bound the correction to
the main term 3/(2p) by 5/p² and telescope over all integers.
-/

@[expose] public section
namespace MooreDensity
open Finset
noncomputable section

def logDensity (p : ℕ) : ℝ := 3*((p:ℝ)-1)^3/(2*(p:ℝ)^4)

theorem logDensity_error (p : ℕ) (hp : 5 ≤ p) :
    3/(2*(p:ℝ)) - 5/(p:ℝ)^2 ≤ logDensity p ∧ logDensity p ≤ 3/(2*(p:ℝ)) := by
  have hpr : 5 ≤ (p:ℝ) := by exact_mod_cast hp
  have hpos : 0 < (p:ℝ) := by linarith
  unfold logDensity
  constructor <;> field_simp <;> nlinarith [sq_nonneg ((p:ℝ)-1)]

theorem logDensity_bounds (p : ℕ) (hp : 5 ≤ p) :
    0 < logDensity p ∧ logDensity p ≤ 1/2 ∧ logDensity p ≤ 3/(p:ℝ) := by
  obtain ⟨lo,hi⟩ := logDensity_error p hp
  have hpr : 5 ≤ (p:ℝ) := by exact_mod_cast hp
  have hpos : 0 < (p:ℝ) := by linarith
  refine ⟨lt_of_lt_of_le ?_ lo, hi.trans ?_, hi.trans ?_⟩ <;> field_simp <;> linarith

private theorem local_product (p : ℝ) (hp : 5 ≤ p) (g : ℝ)
    (hg : 3/(2*p) - 5/p^2 ≤ g) :
    1 - g ≤ ((1 - 1/p^2)⁻¹)^10 * (1 - 1/p)^(3/2:ℝ) := by
  have pp : 0 < p := by linarith
  have hh : (1:ℝ)/2 ≤ 1 - 3/(2*p) := by field_simp; linarith
  have hs : 1 - 3/(2*p) ≤ (1 - 1/p)^(3/2:ℝ) := by
    have h := one_add_mul_self_le_rpow_one_add
      (s := -(1/p)) (by field_simp; linarith) (p := 3/2) (by norm_num)
    rw [← sub_eq_add_neg] at h
    exact le_trans (by field_simp; linarith) h
  have hp2 : 0 < p^2 - 1 := by nlinarith
  have hb : 1 + 10/p^2 ≤ ((1 - 1/p^2)⁻¹)^10 := by
    calc
      _ ≤ 1 + (10:ℕ) * (1/(p^2-1)) := by
        norm_num
        field_simp
        linarith
      _ ≤ (1 + 1/(p^2-1))^10 :=
        one_add_mul_le_pow (by linarith [show 0 < 1/(p^2-1) by positivity]) _
      _ = _ := by
        congr 1
        apply eq_inv_of_mul_eq_one_left
        field_simp
        ring
  calc
    _ ≤ (1 + 10/p^2) * (1 - 3/(2*p)) := by
      have h := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 10/p^2)
      field_simp at h hg ⊢
      nlinarith [mul_le_mul_of_nonneg_right hg pp.le]
    _ ≤ _ := mul_le_mul hb hs (by linarith) (by positivity)

private theorem prod_real_pow (P : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p) (r : ℝ) :
    (∏ p ∈ P, (f p)^r) = (∏ p ∈ P, f p)^r := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hS : ∀ p ∈ S, 0 ≤ f p := fun p hp => hf p (mem_insert_of_mem hp)
    rw [prod_insert ha,prod_insert ha, ih hS,
      Real.mul_rpow (hf a (mem_insert_self _ _)) (prod_nonneg hS)]

theorem logDensity_prod (P : Finset ℕ) (hP : ∀ p ∈ P, 5 ≤ p) :
    (∏ p ∈ P, (1 - logDensity p)) ≤ 1024 * (∏ p ∈ P, (1 - 1/(p:ℝ))) ^ (3/2:ℝ) := by
  have hf (p : ℕ) (hp : p ∈ P) : 0 ≤ 1 - 1/(p:ℝ) := by
    have hpr : 5 ≤ (p:ℝ) := by exact_mod_cast hP p hp
    have hpos : 0 < (p:ℝ) := by linarith
    field_simp
    linarith
  have hmul : (∏ p ∈ P, (1 - logDensity p)) ≤
      ∏ p ∈ P, (((1 - 1/(p:ℝ)^2)⁻¹)^10 * (1 - 1/(p:ℝ))^(3/2:ℝ)) := by
    apply prod_le_prod₀
    · intro p hp
      linarith [(logDensity_bounds p (hP p hp)).2.1]
    · intro p hp
      exact local_product p (by exact_mod_cast hP p hp) _ (logDensity_error p (hP p hp)).1
  rw [prod_mul_distrib, prod_pow, prod_inv_distrib, prod_real_pow P _ hf] at hmul
  apply hmul.trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (prod_nonneg hf) _)
  have lo := prod_square_correction P (fun p hp => le_trans (by decide) (hP p hp))
  have up := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/2) lo
  rw [one_div,one_div] at up
  have up' : (∏ p ∈ P, (1 - 1/(p:ℝ)^2))⁻¹ ≤ 2 := up.trans (by norm_num)
  exact (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) up' 10).trans (by norm_num)

end
end MooreDensity

