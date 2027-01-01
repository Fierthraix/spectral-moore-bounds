module

public import OddCells
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local densities and product estimate for the two-coordinate sieve

The correction to the linear term 5/(2p) is bounded by 5/p². The
convergent correction product is bounded by telescoping over all integers.
-/

@[expose] public section
namespace MooreDensity
open Finset
noncomputable section

def oddDensity (p : ℕ) : ℝ :=
  ((p * (p-1) * (2*p-1 + ((p-1)/2 - if p%4=3 then 1 else 0)) : ℕ) : ℝ) / (p:ℝ)^4

theorem oddDensity_eq (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (s : ZMod p) (hs : s ≠ 0) :
    oddDensity p = ((oddCells p s).card : ℝ) / (p:ℝ)^4 := by
  rw [oddCells_card p (by omega) s hs]
  rfl

theorem oddDensity_error (p : ℕ) (hp : 5 ≤ p) :
    5/(2*(p:ℝ)) - 5/(p:ℝ)^2 ≤ oddDensity p ∧ oddDensity p ≤ 5/(2*(p:ℝ)) := by
  let n := 2*p-1 + ((p-1)/2 - if p%4=3 then 1 else 0)
  have hn : 5*p ≤ 2*n + 5 ∧ 2*n ≤ 5*p := by unfold n; split <;> omega
  have ln : 5*(p:ℝ) ≤ 2*(n:ℝ) + 5 := by exact_mod_cast hn.1
  have un : 2*(n:ℝ) ≤ 5*(p:ℝ) := by exact_mod_cast hn.2
  have hpr : 5 ≤ (p:ℝ) := by exact_mod_cast hp
  have hpos : 0 < (p:ℝ) := by linarith
  change _ ≤ (((p * (p-1) * n : ℕ) : ℝ) / (p:ℝ)^4) ∧
    (((p * (p-1) * n : ℕ) : ℝ) / (p:ℝ)^4) ≤ _
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right ln (by linarith : 0 ≤ (p:ℝ)-1)]
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_right un (by linarith : 0 ≤ (p:ℝ)-1)]

theorem oddDensity_bounds (p : ℕ) (hp : 5 ≤ p) :
    0 < oddDensity p ∧ oddDensity p ≤ 1/2 ∧ oddDensity p ≤ 3/(p:ℝ) := by
  obtain ⟨lo,hi⟩ := oddDensity_error p hp
  have hpr : 5 ≤ (p:ℝ) := by exact_mod_cast hp
  have hpos : 0 < (p:ℝ) := by linarith
  refine ⟨lt_of_lt_of_le ?_ lo, hi.trans ?_, hi.trans ?_⟩ <;> field_simp <;> linarith

private theorem telescope (n : ℕ) :
    (∏ p ∈ Icc 2 (n+1), (1 - 1/(p:ℝ)^2)) =
      ((n:ℝ)+2) / (2*((n:ℝ)+1)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [prod_Icc_succ_top (by omega), ih]
    push_cast
    field_simp
    ring

theorem prod_square_correction (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (1:ℝ)/2 ≤ ∏ p ∈ P, (1 - 1/(p:ℝ)^2) := by
  obtain ⟨n,hn⟩ := P.exists_nat_subset_range
  have ht : P ⊆ Icc 2 (n+1) := by
    intro p hp
    have := mem_range.mp (hn hp)
    exact mem_Icc.mpr ⟨hP p hp, by omega⟩
  apply le_trans _ (prod_le_prod_of_subset_of_le_one₀ ht ?_ ?_)
  · rw [telescope]
    field_simp
    linarith
  · intro p hp
    have hl : 2 ≤ (p:ℝ) := by exact_mod_cast (mem_Icc.mp hp).1
    have hpos : 0 < (p:ℝ) := by linarith
    field_simp
    nlinarith
  · intro p _ _
    exact sub_le_self _ (by positivity)

private theorem local_product (p : ℝ) (hp : 5 ≤ p) (g : ℝ)
    (hg : 5/(2*p) - 5/p^2 ≤ g) :
    1 - g ≤ ((1 - 1/p^2)⁻¹)^10 * (1 - 1/p)^(5/2:ℝ) := by
  have pp : 0 < p := by linarith
  have hh : (1:ℝ)/2 ≤ 1 - 5/(2*p) := by field_simp; linarith
  have hs : 1 - 5/(2*p) ≤ (1 - 1/p)^(5/2:ℝ) := by
    have h := one_add_mul_self_le_rpow_one_add
      (s := -(1/p)) (by field_simp; linarith) (p := 5/2) (by norm_num)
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
    _ ≤ (1 + 10/p^2) * (1 - 5/(2*p)) := by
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

theorem oddDensity_prod (P : Finset ℕ) (hP : ∀ p ∈ P, 5 ≤ p) :
    (∏ p ∈ P, (1 - oddDensity p)) ≤ 1024 * (∏ p ∈ P, (1 - 1/(p:ℝ))) ^ (5/2:ℝ) := by
  have hf (p : ℕ) (hp : p ∈ P) : 0 ≤ 1 - 1/(p:ℝ) := by
    have hpr : 5 ≤ (p:ℝ) := by exact_mod_cast hP p hp
    have hpos : 0 < (p:ℝ) := by linarith
    field_simp
    linarith
  have hmul : (∏ p ∈ P, (1 - oddDensity p)) ≤
      ∏ p ∈ P, (((1 - 1/(p:ℝ)^2)⁻¹)^10 * (1 - 1/(p:ℝ))^(5/2:ℝ)) := by
    apply prod_le_prod₀
    · intro p hp
      linarith [(oddDensity_bounds p (hP p hp)).2.1]
    · intro p hp
      exact local_product p (by exact_mod_cast hP p hp) _ (oddDensity_error p (hP p hp)).1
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
