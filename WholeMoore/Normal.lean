module

public import Mertens
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Uniform control of the number of small prime divisors

A finite Euler product controls a fractional moment at each scale. Grouping
the cutoffs by the dyadic size of their logarithms makes the losses summable.
The exceptional set includes every integer failing at any scale, however large.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox

open Finset
open scoped Classical

/-- The number of distinct prime divisors of n up to and including 2^m. -/
def omegaCount (n m : ℕ) : ℕ := ((2^m : ℕ).primesLE.filter (fun p => p ∣ n)).card

theorem omegaCount_mono (n : ℕ) : Monotone (omegaCount n) := by
  intro m m' h
  apply card_le_card
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  obtain ⟨h₃,h₄⟩ := Nat.mem_primesLE.mp h₁
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
    ⟨h₃.trans (Nat.pow_le_pow_right (by decide) h),h₄⟩,h₂⟩

private theorem shifted_count (X d : ℕ) :
    (((Icc 2 X).filter (fun k => d ∣ k-1)).card : ℝ) ≤ X / (d : ℝ) := by
  refine le_trans ?_ (Nat.cast_div_le (m := X) (n := d))
  rw [← Nat.card_multiples', Nat.cast_le]
  apply card_le_card_of_injOn (fun k => k-1)
  · intro k hk
    obtain ⟨hk,hd⟩ := mem_filter.mp hk
    obtain ⟨_,_⟩ := mem_Icc.mp hk
    change k-1 ∈ _
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hd⟩
  · intro k hk l hl h
    have := (mem_Icc.mp (mem_filter.mp hk).1).1
    have := (mem_Icc.mp (mem_filter.mp hl).1).1
    dsimp at h
    omega

private theorem shifted_term (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (X : ℕ) :
    (∑ k ∈ Icc 2 X, ∏ p ∈ s, (if p ∣ k-1 then (9/200:ℝ) else 0)) ≤
      X * ∏ p ∈ s, ((9/200:ℝ)/p) := by
  let d := ∏ p ∈ s, p
  calc
    _ ≤ ∑ k ∈ Icc 2 X, (if d ∣ k-1 then (9/200:ℝ)^s.card else 0) := by
      apply sum_le_sum
      intro k hk
      by_cases h : ∀ p ∈ s, p ∣ k-1
      · have hsub : s ⊆ (k-1).primeFactors := by
          intro p hp
          have := (mem_Icc.mp hk).1
          exact Nat.mem_primeFactors.mpr ⟨hs p hp,h p hp,by omega⟩
        have hd : d ∣ k-1 :=
          dvd_trans (prod_dvd_prod_of_subset s _ (fun p => p) hsub) (Nat.prod_primeFactors_dvd _)
        rw [ite_eq_left hd, ← prod_const]
        exact le_of_eq (prod_congr rfl (fun p hp => ite_eq_left (h p hp)))
      · push Not at h
        obtain ⟨p,hp,hpn⟩ := h
        rw [prod_eq_zero hp (ite_eq_right hpn)]
        split <;> positivity
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, prod_div_distrib, prod_const, ← Nat.cast_prod,
        ← mul_div_assoc, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (shifted_count X d)
        (by positivity)

private theorem shifted_moment (m X : ℕ) :
    (∑ k ∈ Icc 2 X, (209/200 : ℝ)^omegaCount (k-1) m) ≤
      X * ∏ p ∈ (2^m:ℕ).primesLE, (1 + (9/200:ℝ)/p) := by
  let P := (2^m:ℕ).primesLE
  have he (k : ℕ) : (209/200:ℝ)^omegaCount (k-1) m =
      ∑ s ∈ P.powerset, ∏ p ∈ s, (if p ∣ k-1 then (9/200:ℝ) else 0) := by
    unfold omegaCount
    rw [← prod_const, prod_filter, ← prod_one_add]
    apply prod_congr rfl
    intro p _
    split <;> norm_num
  simp_rw [he]
  rw [sum_comm, prod_one_add, mul_sum]
  exact sum_le_sum (fun s hs => shifted_term s
    (fun _ hp => Nat.prime_of_mem_primesLE (mem_powerset.mp hs hp)) X)

private theorem local_rpow (p : ℕ) (hp : p.Prime) :
    1 + (9/200:ℝ)/p ≤ (1 - 1/(p:ℝ)) ^ (-(9/200:ℝ)) := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hpos : 0 < 1 - 1/(p:ℝ) :=
    sub_pos.mpr (div_lt_one (by linarith : 0 < (p:ℝ)) |>.mpr hp')
  rw [Real.rpow_def_of_pos hpos, add_comm]
  apply (Real.add_one_le_exp _).trans
  apply Real.exp_le_exp.mpr
  rw [div_eq_mul_one_div (9/200:ℝ)]
  linarith [Real.log_le_sub_one_of_pos hpos]

private theorem euler_scale (j : ℕ) :
    (∏ p ∈ (2^(2^(j+1)):ℕ).primesLE, (1 + (9/200:ℝ)/p)) ≤
        (48:ℝ)^(9/200:ℝ) * ((2:ℝ)^j)^(9/200:ℝ) := by
  let m := 2^(j+1)
  let P := (2^m:ℕ).primesLE
  have hp (p : ℕ) (h : p ∈ P) : p.Prime := Nat.prime_of_mem_primesLE h
  have hpos (p : ℕ) (h : p ∈ P) : 0 ≤ 1-1/(p:ℝ) := by
    have h' : 1 < (p:ℝ) := by exact_mod_cast (hp p h).one_lt
    exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p:ℝ))).mpr h'.le)
  have hm : 1 ≤ m := Nat.one_le_pow _ _ (by decide)
  have hy : (2:ℝ) ≤ 2^m := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm
  have he := mertens_lower P _ hy (fun p h => ⟨hp p h,by
    exact_mod_cast Nat.le_of_mem_primesLE h⟩)
  have hl : 24 * Real.log ((2:ℝ)^m) ≤ 48 * (2:ℝ)^j := by
    rw [Real.log_pow]
    have hme : (m:ℝ) = (2:ℝ)^j * 2 := by unfold m; push_cast; rw [pow_succ]
    have h := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)) (Nat.cast_nonneg (α := ℝ) m)
    linarith
  have h₀ : 0 < 24 * Real.log ((2:ℝ)^m) :=
    mul_pos (by norm_num) (Real.log_pos (by linarith))
  calc
    _ ≤ ∏ p ∈ P, (1-1/(p:ℝ))^(-(9/200:ℝ)) :=
      prod_le_prod₀ (fun _ _ => by positivity) (fun p h => local_rpow p (hp p h))
    _ = (∏ p ∈ P, (1-1/(p:ℝ)))^(-(9/200:ℝ)) := Real.finsetProd_rpow P _ hpos _
    _ ≤ (1/(24*Real.log ((2:ℝ)^m)))^(-(9/200:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) he (by norm_num)
    _ = (24*Real.log ((2:ℝ)^m))^(9/200:ℝ) := by
      rw [one_div, Real.inv_rpow h₀.le, Real.rpow_neg h₀.le, inv_inv]
    _ ≤ (48 * (2:ℝ)^j)^(9/200:ℝ) := Real.rpow_le_rpow h₀.le hl (by norm_num)
    _ = _ := Real.mul_rpow (by norm_num) (by positivity)

/-- Degrees where the bound fails at some cutoff. -/
def normalExceptions (C : ℝ) (X : ℕ) : Finset ℕ :=
  (Icc 2 X).filter (fun k => ∃ m : ℕ,
    C*(1+(m:ℝ))^(37/50:ℝ) < (2:ℝ)^omegaCount (k-1) m)

theorem mem_normalExceptions {C : ℝ} {X k : ℕ} :
    k ∈ normalExceptions C X ↔ k ∈ Icc 2 X ∧ ∃ m : ℕ,
      C*(1+(m:ℝ))^(37/50:ℝ) < (2:ℝ)^omegaCount (k-1) m := mem_filter

private def scaleBad (D : ℝ) (X j : ℕ) : Finset ℕ :=
  (Icc 2 X).filter (fun k =>
    D*((2:ℝ)^j)^(37/800:ℝ) < (209/200:ℝ)^omegaCount (k-1) (2^(j+1)))

private theorem to_scale {D : ℝ} (hD : 0 < D) {X k : ℕ}
    (hk : k ∈ normalExceptions (D^16) X) : ∃ j : ℕ, k ∈ scaleBad D X j := by
  obtain ⟨hk, m, hm⟩ := mem_filter.mp hk
  let j := Nat.log 2 (m+1)
  have hl : (2:ℝ)^j ≤ 1+(m:ℝ) := by
    rw [add_comm]
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)
  have hu : m ≤ 2^(j+1) :=
    le_trans (Nat.le_succ m) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m+1)).le
  refine ⟨j,mem_filter.mpr ⟨hk,?_⟩⟩
  apply lt_of_pow_lt_pow_left₀ 16 (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
  have he : (37/800:ℝ) * ((16:ℕ):ℝ) = 37/50 := by norm_num
  rw [he]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hl (by norm_num)) (by positivity)) ?_
  apply lt_of_lt_of_le hm
  rw [← pow_mul, mul_comm _ 16, pow_mul]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (omegaCount_mono (k-1) hu)).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ (209/200:ℝ)^16) _)

private def rate : ℝ := (2:ℝ)^(-(1/800:ℝ))

private theorem scale_count {D : ℝ} (hD : 0 < D) (X j : ℕ) :
    ((scaleBad D X j).card : ℝ) ≤ (X * (48:ℝ)^(9/200:ℝ) / D) * rate^j := by
  have hs : ((scaleBad D X j).card : ℝ) * (D*((2:ℝ)^j)^(37/800:ℝ)) ≤
      X * ((48:ℝ)^(9/200:ℝ) * ((2:ℝ)^j)^(9/200:ℝ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    calc
      _ ≤ ∑ k ∈ scaleBad D X j, (209/200:ℝ)^omegaCount (k-1) (2^(j+1)) :=
        sum_le_sum (fun _ h => (mem_filter.mp h).2.le)
      _ ≤ ∑ k ∈ Icc 2 X, (209/200:ℝ)^omegaCount (k-1) (2^(j+1)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ _ := (shifted_moment _ _).trans
        (mul_le_mul_of_nonneg_left (euler_scale j) (by positivity))
  have hr : rate^j = ((2:ℝ)^j)^(9/200:ℝ) / ((2:ℝ)^j)^(37/800:ℝ) := by
    unfold rate
    rw [← Real.rpow_sub (by positivity), ← Real.rpow_natCast_mul (by norm_num),
      ← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    ring
  rw [hr, div_mul_div_comm, le_div_iff₀ (by positivity), mul_assoc]
  exact hs

private theorem scale_union {D : ℝ} (hD : 0 < D) (X : ℕ) :
    ∃ N : ℕ, normalExceptions (D^16) X ⊆ (Ico 0 N).biUnion (scaleBad D X) := by
  have hc (k) (hk : k ∈ normalExceptions (D^16) X) := to_scale hD hk
  choose! j hj using hc
  obtain ⟨N,hN⟩ := ((normalExceptions (D^16) X).image j).exists_le
  refine ⟨N+1,fun k hk => mem_biUnion.mpr ⟨j k,mem_Ico.mpr ⟨Nat.zero_le _,?_⟩,hj k hk⟩⟩
  exact Nat.lt_succ_of_le (hN _ (mem_image_of_mem j hk))

/-- A uniform normal-order bound at all prime cutoffs, including cutoffs beyond X. -/
theorem normal_order (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → ((normalExceptions C X).card : ℝ) ≤ ε*X := by
  have hr : 0 ≤ rate := by unfold rate; positivity
  have hr' : rate < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hdiff : 0 < 1 - rate := sub_pos.mpr hr'
  let D := (48:ℝ)^(9/200:ℝ)/(ε*(1-rate))
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D^16,by positivity,fun X _ => ?_⟩
  obtain ⟨N,hN⟩ := scale_union hD X
  calc
    _ ≤ ∑ j ∈ Ico 0 N, ((scaleBad D X j).card : ℝ) := by
      exact_mod_cast (card_le_card hN).trans card_biUnion_le
    _ ≤ ∑ j ∈ Ico 0 N, (X * (48:ℝ)^(9/200:ℝ) / D) * rate^j :=
      sum_le_sum fun j _ => scale_count hD X j
    _ ≤ (X * (48:ℝ)^(9/200:ℝ) / D) * (rate^0 / (1-rate)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr hr') (by positivity)
    _ = ε*X := by
      unfold D
      rw [pow_zero]
      field_simp

end MooreDensity.DetBox
end
