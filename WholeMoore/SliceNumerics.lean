module

public import SoftNumbers
import all SoftNumbers
import all SoftShape

/-!
# Uniform numerical sieve estimate with a fixed coordinate

At a prime dividing m the lower bound on the local density may be
dropped. We pay the factor 1+20/p only at those primes. The constant
is uniform for all real dimensions from 1 through 11/4.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.Soft

open Finset Real

structure SliceShape (m : ℕ) (g : ℕ → ℝ) (r : ℝ) : Prop where
  bound : ∀ p : ℕ, p.Prime → 5 ≤ p → 0 ≤ g p ∧ g p ≤ 1/2 ∧ g p ≤ 3/(p:ℝ)
  first : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬p ∣ m → r/p-20/(p:ℝ)^2 ≤ g p

def sliceFactor (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, (1+20/(p:ℝ))

theorem sliceFactor_ge_one (m : ℕ) : 1 ≤ sliceFactor m :=
  one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by positivity)

variable {m : ℕ} {g : ℕ → ℝ} {r : ℝ}

private theorem slice_local (p : ℝ) (hp : 5 ≤ p) (z : ℝ) (hz : 0 ≤ z)
    (hr : 1 ≤ r) (hr' : r ≤ 11/4) (skip : Prop) [Decidable skip]
    (hfirst : ¬skip → r/p-20/p^2 ≤ z) :
    1 - z ≤ (((1 - 1/p^2)⁻¹)^50 * (1 - 1/p)^r) * (if skip then 1+20/p else 1) := by
  have pp : 0 < p := by linarith
  have hh : (2:ℝ)/5 ≤ 1 - r/p := by field_simp; linarith
  have hs : 1 - r/p ≤ (1 - 1/p)^r := by
    have h := one_add_mul_self_le_rpow_one_add (s := -(1/p)) (by field_simp; linarith) hr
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
  have hm := mul_le_mul hb hs (by linarith) (by positivity)
  split
  · apply le_trans _ (mul_le_mul_of_nonneg_right hm (by positivity))
    have ha : 1 ≤ (1-r/p)*(1+20/p) := by
      have h := mul_le_mul_of_nonneg_right hr' pp.le
      field_simp
      nlinarith
    refine (sub_le_self _ hz).trans (ha.trans ?_)
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by linarith) (by linarith [show 0 ≤ 50/p^2 by positivity])
  · rw [mul_one]
    have hg := hfirst (by assumption)
    apply le_trans _ hm
    have h := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 50/p^2)
    field_simp at h hg ⊢
    nlinarith [mul_le_mul_of_nonneg_right hg pp.le]

theorem SliceShape.prod (h : SliceShape m g r) (hm : 0 < m) (hr : 1 ≤ r)
    (hr' : r ≤ 11/4) (P : Finset ℕ) (hP : ∀ p ∈ P, 5 ≤ p)
    (hprime : ∀ p ∈ P, Nat.Prime p) :
    (∏ p ∈ P, (1 - g p)) ≤
      2^50 * (∏ p ∈ P, (1 - 1/(p:ℝ))) ^ r * sliceFactor m := by
  have hf (p : ℕ) (hp : p ∈ P) : 0 ≤ 1 - 1/(p:ℝ) := by
    have hpr : 5 ≤ (p:ℝ) := by exact_mod_cast hP p hp
    have hpos : 0 < (p:ℝ) := by linarith
    field_simp
    linarith
  have hmul : (∏ p ∈ P, (1 - g p)) ≤ ∏ p ∈ P,
      ((((1 - 1/(p:ℝ)^2)⁻¹)^50 * (1 - 1/(p:ℝ))^r) *
        (if p ∣ m then 1+20/(p:ℝ) else 1)) := by
    apply prod_le_prod₀
    · intro p hp
      linarith [(h.bound p (hprime p hp) (hP p hp)).2.1]
    · intro p hp
      exact slice_local p (by exact_mod_cast hP p hp) _ (h.bound p (hprime p hp) (hP p hp)).1
        hr hr' _ (h.first p (hprime p hp) (hP p hp))
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow,prod_inv_distrib,prod_real_pow P _ hf,
    ← prod_filter] at hmul
  have hsub : P.filter (fun p => p ∣ m) ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime p hp,hd,hm.ne'⟩
  have h₀ := Real.rpow_nonneg (prod_nonneg hf) r
  refine hmul.trans (mul_le_mul (mul_le_mul_of_nonneg_right ?_ h₀)
    (prod_le_prod_of_subset_of_one_le₀ hsub (fun _ _ => by positivity)
      (fun _ _ _ => le_add_of_nonneg_right (by positivity))) (prod_nonneg fun _ _ => by positivity)
        (mul_nonneg (by positivity) h₀))
  have lo := prod_square_correction P (fun p hp => le_trans (by decide) (hP p hp))
  have up := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1/2) lo
  rw [one_div,one_div] at up
  have up' : (∏ p ∈ P, (1 - 1/(p:ℝ)^2))⁻¹ ≤ 2 := up.trans (by norm_num)
  exact (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) up' 50).trans (by norm_num)

private theorem slice_cutoff (hg' : SliceShape m g r) (n : ℕ) (hn : 2000 ≤ n) :
    1 / weightMass (smallP n) g (level n) ≤
      2 * ∏ p ∈ smallP n, (1 - g p) := by
  obtain ⟨ht,_,h₁⟩ := cutoff_log n hn
  have hprime (p) (h : p ∈ smallP n) := ((mem_small n p).mp h).2.1
  have hg (p) (h : p ∈ smallP n) := hg'.bound p (hprime p h) ((mem_small n p).mp h).2.2
  have h₂ : (∑ p ∈ smallP n, g p * log p) ≤
      3 * (∑ p ∈ smallP n, log p / p) := by
    rw [mul_sum]
    refine sum_le_sum (fun p h => ?_)
    apply le_trans (mul_le_mul_of_nonneg_right (hg p h).2.2
      (log_nonneg (by exact_mod_cast (hprime p h).pos)))
    exact le_of_eq (by ring)
  have h₃ := prime_log_sum (smallP n) (threshold n) ht.le
    (fun p h => ⟨hprime p h,by exact_mod_cast ((mem_small n p).mp h).1⟩)
  exact inverse_mass hprime (fun p h => (hg p h).1)
    (fun p h => (hg p h).2.1.trans_lt (by norm_num))
    (one_lt_pow₀ (by decide : (1:ℕ)<2) (by omega : n/100 ≠ 0)) (by linarith)

private theorem common_scale (n : ℕ) (hr' : r ≤ 11/4) :
    (24000:ℝ)^(11/4:ℝ)/(1+(n:ℝ))^(11/4:ℝ) ≤
      (24000:ℝ)^(11/4:ℝ)/(1+(n:ℝ))^r := by
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.rpow_le_rpow_of_exponent_le (by simp) hr')

theorem slice_inverse_mass (hg' : SliceShape m g r) (hm : 0 < m) (hr : 1 ≤ r)
    (hr' : r ≤ 11/4) (n : ℕ) :
    1 / weightMass (smallP n) g (level n) ≤
      2^51 * ((24000:ℝ)^(11/4:ℝ)/(1+(n:ℝ))^r) * sliceFactor m := by
  have hf := sliceFactor_ge_one m
  by_cases hn : n < 2000
  · have hw : 1 ≤ weightMass (smallP n) g (level n) := by
      apply weightMass_ge_one (one_le_pow₀ (by decide : (1:ℕ) ≤ 2))
      intro p hp
      obtain ⟨h₀,h₁,_⟩ := hg'.bound p ((mem_small n p).mp hp).2.1 ((mem_small n p).mp hp).2.2
      exact ⟨h₀,h₁⟩
    have hs := (decay n hn).trans (common_scale n hr')
    exact (one_div_le_one_div_of_le zero_lt_one hw).trans (by
      rw [div_one]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hs) hf)
  obtain ⟨ht,h₁,_⟩ := cutoff_log n (by omega)
  have h₀ := log_pos ht
  have hp (p) (h : p ∈ smallP n) := ((mem_small n p).mp h).2
  have he : (∏ p ∈ smallP n, (1-1/(p:ℝ))) ≤ 24000/(1+(n:ℝ)) := by
    apply le_trans (mertens_upper (smallP n) (threshold n) ht hp
      (fun p hq h5 hl => (mem_small n p).mpr ⟨by exact_mod_cast hl,hq,h5⟩))
    field_simp
    linarith
  have hpos : 0 ≤ ∏ p ∈ smallP n, (1-1/(p:ℝ)) := by
    apply prod_nonneg
    intro p h
    have h' : 1 ≤ (p:ℝ) := by exact_mod_cast (hp p h).1.pos
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) h' |>.trans (by norm_num))
  have h₂ := Real.rpow_le_rpow hpos he (by linarith : 0 ≤ r)
  rw [Real.div_rpow (by norm_num) (by positivity)] at h₂
  have h₃ := hg'.prod hm hr hr' (smallP n) (fun p h => (hp p h).2) (fun p h => (hp p h).1)
  have h₄ := h₂.trans (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 24000) hr') (by positivity))
  have h₅ := h₃.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₄ (by positivity)) (by linarith))
  exact (slice_cutoff hg' n (by omega)).trans ((mul_le_mul_of_nonneg_left h₅ (by norm_num :
    (0:ℝ) ≤ 2)).trans_eq (by ring))

theorem slice_numerics : ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) (g : ℕ → ℝ) (r : ℝ),
    0 < m → 1 ≤ r → r ≤ 11/4 → SliceShape m g r →
    1 / weightMass (smallP n) g (level n) + 6*(level n:ℝ)^6/(2:ℝ)^n ≤
      C * sliceFactor m / (1+(n:ℝ))^r := by
  refine ⟨((2:ℝ)^51+6) * (24000:ℝ)^(11/4:ℝ), by positivity, ?_⟩
  intro n m g r hm hr hr' hg
  have he := (log_error n).trans (common_scale n hr')
  have ht := he.trans (le_mul_of_one_le_right (by positivity) (sliceFactor_ge_one m))
  rw [mul_div_assoc 6]
  apply le_trans (add_le_add (slice_inverse_mass hg hm hr hr' n)
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 6)))
  exact le_of_eq (by ring)

/-- Sufficient conditions stated using the two slice dimensions and zero
local weight at divisors of the fixed coordinate. -/
theorem slice_numerics_cases : ∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ) (g : ℕ → ℝ) (r : ℝ),
    0 < m → (r = 2 ∨ r = 9/4) →
    (∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ m → g p = 0) →
    (∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p ∣ m →
      0 ≤ g p ∧ g p ≤ min (1/2:ℝ) (3/(p:ℝ)) ∧ r/p - 20/(p:ℝ)^2 ≤ g p) →
    1 / weightMass (smallP n) g (level n) + 6*(level n:ℝ)^6/(2:ℝ)^n ≤
      C * (∏ p ∈ m.primeFactors, (1+20/(p:ℝ))) / (1+(n:ℝ))^r := by
  obtain ⟨C,hC,ht⟩ := slice_numerics
  refine ⟨C,hC,?_⟩
  intro n m g r hm hr hz hg
  apply ht n m g r hm (by rcases hr with rfl|rfl <;> norm_num)
    (by rcases hr with rfl|rfl <;> norm_num)
  refine ⟨?_,fun p hp h₅ hn => (hg p hp h₅ hn).2.2⟩
  intro p hp h₅
  by_cases h : p ∣ m
  · rw [hz p hp h₅ h]
    exact ⟨le_rfl, by norm_num, by positivity⟩
  · obtain ⟨h₀,h₁,_⟩ := hg p hp h₅ h
    exact ⟨h₀,le_min_iff.mp h₁⟩

end MooreDensity.Soft
end
