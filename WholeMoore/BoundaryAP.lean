module

public import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Reciprocal mass of primes in a fixed reduced progression

The prime number theorem applied at powers of two shows that the
normalized dyadic counts dominate a multiple of the harmonic series.
Each prime p contributes at most 2/p to their sum.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.Boundary
open Finset Filter Real
open scoped Topology

private def ap (q a i : ℕ) : Finset ℕ :=
  (Ioc 0 (2^i)).filter fun p => p.Prime ∧ p ≡ a [MOD q]

private theorem dyadic_diverges {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    ¬Summable (fun i => ((ap q a i).card : ℝ) / 2^i) := by
  intro h
  let c := (q.totient : ℝ)⁻¹ / 2
  have hc : 0 < c := by
    have := Nat.totient_pos.mpr (NeZero.pos q)
    unfold c
    positivity
  have hl := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))))
  have hle : c < (q.totient : ℝ)⁻¹ := by unfold c at *; linarith
  apply Real.not_summable_natCast_inv
  apply (h.mul_left (log 2/c)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hl.eventually_const_lt hle, eventually_gt_atTop 0] with i hi hip
  simp only [Function.comp_apply, Nat.floor_natCast] at hi
  simp only [Nat.cast_pow,Nat.cast_ofNat,log_pow] at hi
  change c < ((ap q a i).card : ℝ) * (↑i * log 2) / 2^i at hi
  rw [Real.norm_of_nonneg (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < c * (i:ℝ) by positivity)
  calc
    _ = c := by field_simp
    _ ≤ ((ap q a i).card : ℝ) * (↑i * log 2) / 2^i := hi.le
    _ = _ := by field_simp

private theorem dyadic_prime_bound (p : ℕ) (hp : 0 < p) (N : ℕ) :
    (∑ i ∈ range N, if p ≤ 2^i then (1:ℝ)/2^i else 0) ≤ 2 / p := by
  suffices (∑ i ∈ range N, if p ≤ 2^i then (1:ℝ)/2^i else 0) +
      (if p ≤ 2^N then (2:ℝ)/2^N else 0) ≤ 2 / p from
    le_trans (le_add_of_nonneg_right (by split <;> positivity)) this
  induction N with
  | zero =>
    simp only [range_zero, sum_empty,zero_add,pow_zero]
    split
    · rw [show p=1 by omega]; norm_num
    · positivity
  | succ N ih =>
    rw [sum_range_succ]
    by_cases h : p ≤ 2^N
    · have h' : p ≤ 2^(N+1) := h.trans (Nat.pow_le_pow_right (by decide) (by omega))
      rw [ite_eq_left h] at ih
      rw [ite_eq_left h,ite_eq_left h',pow_succ]
      convert ih using 1
      ring
    · rw [ite_eq_right h,add_zero]
      rw [ite_eq_right h,add_zero] at ih
      split
      next h' =>
        have hz : (∑ i ∈ range N, if p ≤ 2^i then (1:ℝ)/2^i else 0) = 0 := by
          apply sum_eq_zero
          intro i hi
          exact ite_eq_right (fun hi' => h (hi'.trans
            (Nat.pow_le_pow_right (by decide) (mem_range.mp hi).le)))
        rw [hz,zero_add]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast h')
      next => simpa only [add_zero] using ih

private theorem dyadic_sum_bound (q a N : ℕ) :
    (∑ i ∈ range N, ((ap q a i).card : ℝ) / 2^i) ≤
    2 * ∑ p ∈ ap q a N, (p:ℝ)⁻¹ := by
  have hs (i : ℕ) (hi : i ∈ range N) :
      ((ap q a i).card : ℝ) / 2^i =
      ∑ p ∈ ap q a N, if p ≤ 2^i then (1:ℝ)/2^i else 0 := by
    rw [← sum_filter]
    have he : (ap q a N).filter (· ≤ 2^i) = ap q a i := by
      ext p
      have hle : 2^i ≤ (2:ℕ)^N := Nat.pow_le_pow_right (by decide) (mem_range.mp hi).le
      simp only [ap,mem_filter,mem_Ioc]
      grind
    rw [he,sum_const,nsmul_eq_mul]
    ring
  rw [sum_congr rfl hs,sum_comm,mul_sum]
  apply sum_le_sum
  intro p hp
  rw [← div_eq_mul_inv]
  exact dyadic_prime_bound p (mem_Ioc.mp (mem_filter.mp hp).1).1 N

/-- Arbitrarily large finite reciprocal mass remains in any reduced
progression after discarding a fixed initial interval. -/
theorem ap_mass {q a : ℕ} [NeZero q] (ha : a.Coprime q) (M : ℕ) (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≡ a [MOD q] ∧ M < p) ∧
      C ≤ ∑ p ∈ S, (p:ℝ)⁻¹ := by
  by_contra! h
  apply dyadic_diverges ha
  apply summable_of_sum_range_le (c := 2 * (C + ∑ p ∈ Icc 0 M, (p:ℝ)⁻¹)) (fun i => by positivity)
  intro N
  refine (dyadic_sum_bound q a N).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← sum_filter_add_sum_filter_not (ap q a N) (fun p => M < p)]
  apply add_le_add
  · refine (h _ ?_).le
    intro p hp
    obtain ⟨hp,hm⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp hp).2.1,(mem_filter.mp hp).2.2,hm⟩
  · apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro p hp
    exact mem_Icc.mpr ⟨Nat.zero_le _, le_of_not_gt (mem_filter.mp hp).2⟩

end MooreDensity.Boundary
end
