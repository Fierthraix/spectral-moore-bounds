module

public import SoftCube
public import LogNumerics

/-!
# A sieve with dimension eleven fourths
-/

@[expose] public section
namespace MooreDensity.Soft
noncomputable section


open Finset

structure Shape (g : ℕ → ℝ) : Prop where
  bound : ∀ p : ℕ, p.Prime → 5 ≤ p → 0 ≤ g p ∧ g p ≤ 1/2 ∧ g p ≤ 3/(p:ℝ)
  first : ∀ p : ℕ, p.Prime → 5 ≤ p → 11/(4*(p:ℝ))-20/(p:ℝ)^2 ≤ g p

private theorem local_product (p : ℝ) (hp : 5 ≤ p) (g : ℝ)
    (hg : 11/(4*p) - 20/p^2 ≤ g) :
    1 - g ≤ ((1 - 1/p^2)⁻¹)^50 * (1 - 1/p)^(11/4:ℝ) := by
  have pp : 0 < p := by linarith
  have hh : (2:ℝ)/5 ≤ 1 - 11/(4*p) := by field_simp; linarith
  have hs : 1 - 11/(4*p) ≤ (1 - 1/p)^(11/4:ℝ) := by
    have h := one_add_mul_self_le_rpow_one_add
      (s := -(1/p)) (by field_simp; linarith) (p := 11/4) (by norm_num)
    rw [← sub_eq_add_neg] at h
    exact le_trans (by field_simp; linarith) h
  have hp2 : 0 < p^2 - 1 := by nlinarith
  have hb : 1 + 50/p^2 ≤ ((1 - 1/p^2)⁻¹)^50 := by
    calc
      _ ≤ 1 + (50:ℕ) * (1/(p^2-1)) := by
        norm_num
        field_simp
        linarith
      _ ≤ (1 + 1/(p^2-1))^50 :=
        one_add_mul_le_pow (by linarith [show 0 < 1/(p^2-1) by positivity]) _
      _ = _ := by
        congr 1
        apply eq_inv_of_mul_eq_one_left
        field_simp
        ring
  calc
    _ ≤ (1 + 50/p^2) * (1 - 11/(4*p)) := by
      have h := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 50/p^2)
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

theorem Shape.prod {g : ℕ → ℝ} (h : Shape g) (P : Finset ℕ) (hP : ∀ p ∈ P, 5 ≤ p)
    (hprime : ∀ p ∈ P, Nat.Prime p) :
    (∏ p ∈ P, (1 - g p)) ≤ 2^50 * (∏ p ∈ P, (1 - 1/(p:ℝ))) ^ (11/4:ℝ) := by
  have hf (p : ℕ) (hp : p ∈ P) : 0 ≤ 1 - 1/(p:ℝ) := by
    have hpr : 5 ≤ (p:ℝ) := by exact_mod_cast hP p hp
    have hpos : 0 < (p:ℝ) := by linarith
    field_simp
    linarith
  have hmul : (∏ p ∈ P, (1 - g p)) ≤
      ∏ p ∈ P, (((1 - 1/(p:ℝ)^2)⁻¹)^50 * (1 - 1/(p:ℝ))^(11/4:ℝ)) := by
    apply prod_le_prod₀
    · intro p hp
      linarith [(h.bound p (hprime p hp) (hP p hp)).2.1]
    · intro p hp
      exact local_product p (by exact_mod_cast hP p hp) _ (h.first p (hprime p hp) (hP p hp))
  rw [prod_mul_distrib, prod_pow, prod_inv_distrib, prod_real_pow P _ hf] at hmul
  apply hmul.trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (prod_nonneg hf) _)
  have lo := prod_square_correction P (fun p hp => le_trans (by decide) (hP p hp))
  have up := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/2) lo
  rw [one_div,one_div] at up
  have up' : (∏ p ∈ P, (1 - 1/(p:ℝ)^2))⁻¹ ≤ 2 := up.trans (by norm_num)
  exact (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) up' 50).trans (by norm_num)

end
end MooreDensity.Soft
