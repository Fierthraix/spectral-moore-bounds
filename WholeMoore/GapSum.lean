module

public import TailDivisors
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The large-square contribution to the exceptional degree count

Discarding the floors separates the estimate into a reciprocal-square tail
and a harmonic sum. The estimate also covers the empty ranges at X = 0.
-/

@[expose] public section
noncomputable section
namespace MooreDensity

open Finset Filter
open scoped Topology

theorem gap_sum (X T : ℕ) :
    ((∑ w ∈ Ioc T X, ∑ u ∈ Icc 1 X, X/(w^2*u) : ℕ) : ℝ) ≤
      2*(X:ℝ)*(1+Real.log X)/((T:ℝ)+1) := by
  have hh := harmonic_le_one_add_log X
  rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hh
  simp only [Rat.cast_inv, Rat.cast_natCast] at hh
  simp only [Nat.cast_sum]
  calc
    _ ≤ ∑ w ∈ Ioc T X, ∑ u ∈ Icc 1 X,
        (1/(w:ℝ)^2) * ((X:ℝ) * (u:ℝ)⁻¹) := by
      refine sum_le_sum fun w _ => sum_le_sum fun u _ => Nat.cast_div_le.trans ?_
      rw [Nat.cast_mul, Nat.cast_pow, div_eq_mul_inv, mul_inv]
      exact le_of_eq (by ring)
    _ = (∑ w ∈ Ioc T X, 1/(w:ℝ)^2) * ((X:ℝ) * ∑ u ∈ Icc 1 X, (u:ℝ)⁻¹) := by
      simp only [← mul_sum, ← sum_mul]
    _ ≤ 2/((T:ℝ)+1) * ((X:ℝ) * (1+Real.log X)) := by
      exact mul_le_mul (inverse_sq_tail T X) (mul_le_mul_of_nonneg_left hh (by positivity))
        (mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)) (by positivity)
    _ = _ := by ring

theorem gap_vanish {T : ℕ → ℕ}
    (hT : Tendsto (fun X : ℕ => (1+Real.log X)/((T X:ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (2*(X:ℝ)*(1+Real.log X)/((T X:ℝ)+1)) / (X:ℝ))
      atTop (𝓝 0) := by
  have ht := hT.const_mul (2:ℝ)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with X hx
  field_simp

end MooreDensity
end
