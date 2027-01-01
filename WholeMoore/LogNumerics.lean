module

public import LogWeights
public import Mertens
public import Scales
import Sift

/-!
# Uniform decay in the shortest determinant-one box dimension

With R = 2^n we use level 2^⌊n/100⌋ and primes up to 2^⌊n/2000⌋.
The mass bound and the remainder bound hold for every n, including
n = 0. The reciprocal mass estimate is also available separately.
-/

@[expose] public section
namespace MooreDensity
open Finset Real
noncomputable section

private theorem mem_small (n p : ℕ) :
    p ∈ smallP n ↔ p ≤ threshold n ∧ p.Prime ∧ 5 ≤ p := by
  simp only [smallP, mem_filter, mem_range, Nat.lt_succ_iff]

theorem log_mass_ge_one (n : ℕ) :
    1 ≤ weightMass (smallP n) logDensity (level n) := by
  apply weightMass_ge_one (one_le_pow₀ (by decide : (1:ℕ) ≤ 2))
  intro p hp
  obtain ⟨h₀,h₁,_⟩ := logDensity_bounds p ((mem_small n p).mp hp).2.2
  exact ⟨h₀.le,h₁⟩

private theorem cutoff_log (n : ℕ) (hn : 2000 ≤ n) :
    1 < (threshold n:ℝ) ∧ (1+(n:ℝ))/8000 ≤ log (threshold n) ∧
    12 * log (threshold n) ≤ log (level n) := by
  have h : 1 < threshold n :=
    one_lt_pow₀ (by decide : (1:ℕ)<2) (by omega : n/2000 ≠ 0)
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [threshold,level,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,Nat.cast_ofNat]
  have hl : 1/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  constructor
  · have h₁ : 1+(n:ℝ) ≤ 4000 * (↑(n/2000:ℕ):ℝ) :=
      by exact_mod_cast (show 1+n ≤ 4000 * (n/2000) by omega)
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (n/2000))]
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 12 * (n/2000) ≤ n/100 by omega))
      (log_nonneg (by norm_num))

private theorem cutoff_mass (n : ℕ) (hn : 2000 ≤ n) :
    1 / weightMass (smallP n) logDensity (level n) ≤
      2 * ∏ p ∈ smallP n, (1 - logDensity p) := by
  obtain ⟨ht,_,h₁⟩ := cutoff_log n hn
  have hprime (p) (h : p ∈ smallP n) := ((mem_small n p).mp h).2.1
  have hg (p) (h : p ∈ smallP n) := logDensity_bounds p ((mem_small n p).mp h).2.2
  have h₂ : (∑ p ∈ smallP n, logDensity p * log p) ≤
      3 * (∑ p ∈ smallP n, log p / p) := by
    rw [mul_sum]
    refine sum_le_sum (fun p h => ?_)
    apply le_trans (mul_le_mul_of_nonneg_right (hg p h).2.2
      (log_nonneg (by exact_mod_cast (hprime p h).pos)))
    exact le_of_eq (by ring)
  have h₃ := prime_log_sum (smallP n) (threshold n) ht.le
    (fun p h => ⟨hprime p h,by exact_mod_cast ((mem_small n p).mp h).1⟩)
  exact inverse_mass hprime (fun p h => (hg p h).1.le)
    (fun p h => (hg p h).2.1.trans_lt (by norm_num))
    (one_lt_pow₀ (by decide : (1:ℕ)<2) (by omega : n/100 ≠ 0)) (by linarith)

private theorem decay (n : ℕ) (hn : n < 2000) :
    1 ≤ (24000:ℝ)^(3/2:ℝ)/(1+(n:ℝ))^(3/2:ℝ) := by
  apply (one_le_div (by positivity)).mpr
  exact Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast (show 1 + n ≤ 24000 by omega)) (by norm_num)

theorem log_inverse_mass (n : ℕ) :
    1 / weightMass (smallP n) logDensity (level n) ≤
      2048 * (24000:ℝ)^(3/2:ℝ)/(1+(n:ℝ))^(3/2:ℝ) := by
  rw [mul_div_assoc]
  by_cases hn : n < 2000
  · have hm := log_mass_ge_one n
    have hm' := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hm
    linarith [decay n hn]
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
  have h₂ := Real.rpow_le_rpow hpos he (by norm_num : (0:ℝ) ≤ 3/2)
  rw [Real.div_rpow (by norm_num) (by positivity)] at h₂
  have h₃ := logDensity_prod (smallP n) (fun p h => (hp p h).2)
  linarith [cutoff_mass n (by omega)]

private theorem fourth_pow (n : ℕ) (hn : 64 ≤ n) :
    (1+(n:ℝ))^4 ≤ (2:ℝ)^n := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 64 ≤ (n:ℝ) := by exact_mod_cast hn
    have h0 : 0 ≤ (1+(n:ℝ))^4 := by positivity
    rw [Nat.cast_add,Nat.cast_one,pow_succ (2:ℝ)]
    calc
      _ ≤ ((11/10:ℝ) * (1+n))^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by rw [mul_pow]; linarith

private theorem log_error (n : ℕ) :
    (level n:ℝ)^6/(2:ℝ)^n ≤ (24000:ℝ)^(3/2:ℝ)/(1+(n:ℝ))^(3/2:ℝ) := by
  by_cases hn : n < 2000
  · apply le_trans _ (decay n hn)
    apply (div_le_one (by positivity)).mpr
    rw [level, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 1 ≤ 1 + (n:ℝ) := by simp
  have hr : (1+(n:ℝ))^(3/2:ℝ) ≤ (1+(n:ℝ))^2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  apply le_trans (mul_le_mul_of_nonneg_left hr (by positivity))
  apply le_trans _ (le_mul_of_one_le_left (by positivity)
    (Real.one_le_rpow (by norm_num) (by norm_num)))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← pow_mul (1+(n:ℝ)) 2 2]
  apply le_trans (mul_le_mul_of_nonneg_left (fourth_pow n (by omega)) (by positivity))
  rw [level,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem log_numerics : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    1 / weightMass (smallP n) logDensity (level n) + 6*(level n:ℝ)^6/(2:ℝ)^n ≤
      C/(1+(n:ℝ))^(3/2:ℝ) := by
  refine ⟨2054 * (24000:ℝ)^(3/2:ℝ), by positivity, ?_⟩
  intro n
  have h := log_inverse_mass n
  rw [mul_div_assoc] at h
  rw [mul_div_assoc,mul_div_assoc]
  linarith [log_error n]

end
end MooreDensity

