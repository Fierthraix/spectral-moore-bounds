module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Dyadic estimates with an unbalanced boundary

The two side lengths are of orders 2^i and 2^j. When i ≤ j, the condition on
each fixed i and a summable uniform bound imply a vanishing normalized total.
-/

@[expose] public section

namespace MooreDensity

open Filter Topology

/-- Tannery's theorem on the shorter side of the dyadic diagonal. -/
theorem dyadic_summable (F : ℕ → ℕ → ℝ) (w : ℕ → ℝ)
    (hw : Summable w) (hw0 : ∀ i, 0 ≤ w i)
    (hF : ∀ i j, 1 ≤ i → 1 ≤ j → i ≤ j → 0 ≤ F i j ∧ F i j ≤ w i / j)
    (hsmall : ∀ i, 1 ≤ i → Tendsto (fun j : ℕ => (j : ℝ) * F i j) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.Icc 1 (n / 2), (n : ℝ) * F i (n - i))
      atTop (𝓝 0) := by
  let f : ℕ → ℕ → ℝ := fun n i =>
    if i ∈ Finset.Icc 1 (n / 2) then (n : ℝ) * F i (n - i) else 0
  have step (n i : ℕ) (hi : i ∈ Finset.Icc 1 (n / 2)) :
      0 ≤ f n i ∧ f n i ≤ 2 * ((n - i : ℕ) : ℝ) * F i (n - i) ∧
      ((n - i : ℕ) : ℝ) * F i (n - i) ≤ w i := by
    rw [show f n i = (n : ℝ) * F i (n - i) from ite_eq_left hi]
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    obtain ⟨h0, h1⟩ := hF i (n - i) hi1 (by omega) (by omega)
    refine ⟨mul_nonneg (Nat.cast_nonneg _) h0, mul_le_mul_of_nonneg_right ?_ h0, ?_⟩
    · exact_mod_cast (show n ≤ 2 * (n - i) by omega)
    · rw [mul_comm]
      exact (le_div_iff₀ (by exact_mod_cast (show 0 < n - i by omega) :
        (0 : ℝ) < ((n - i : ℕ) : ℝ))).mp h1
  have pointwise (i : ℕ) : Tendsto (fun n => f n i) atTop (𝓝 0) := by
    by_cases hi : 1 ≤ i
    · have ht := ((hsmall i hi).comp (tendsto_sub_atTop_nat i)).const_mul 2
      rw [mul_zero] at ht
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      · filter_upwards [eventually_ge_atTop (2 * i)] with n hn
        exact (step n i (Finset.mem_Icc.mpr ⟨hi, by omega⟩)).1
      · filter_upwards [eventually_ge_atTop (2 * i)] with n hn
        simpa only [Function.comp_apply, mul_assoc] using
          (step n i (Finset.mem_Icc.mpr ⟨hi, by omega⟩)).2.1
    · simp [f, Finset.mem_Icc, hi]
  have hdom (n i : ℕ) : ‖f n i‖ ≤ 2 * w i := by
    by_cases hi : i ∈ Finset.Icc 1 (n / 2)
    · obtain ⟨h0, h1, h2⟩ := step n i hi
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      rw [mul_assoc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    · rw [show f n i = 0 from ite_eq_right hi, norm_zero]
      exact mul_nonneg (by norm_num) (hw0 i)
  have ht := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0)
    (hw.mul_left 2) pointwise (Eventually.of_forall hdom)
  rw [tsum_zero] at ht
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  change (∑' i, f n i) = ∑ i ∈ Finset.Icc 1 (n / 2), (n : ℝ) * F i (n - i)
  rw [tsum_eq_sum (s := Finset.Icc 1 (n / 2)) (fun i hi => show f n i = 0 from ite_eq_right hi)]
  exact Finset.sum_congr rfl fun i hi => ite_eq_left hi

/-- Exponent 3/2 for the shorter side after summing the longer-side primality bound. -/
theorem dyadic_tail (F : ℕ → ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ i j, 1 ≤ i → 1 ≤ j → i ≤ j →
      0 ≤ F i j ∧ F i j ≤ C * (i : ℝ) ^ (-(3 / 2 : ℝ)) / j)
    (hsmall : ∀ i, 1 ≤ i → Tendsto (fun j : ℕ => (j : ℝ) * F i j) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.Icc 1 (n / 2), (n : ℝ) * F i (n - i))
      atTop (𝓝 0) := by
  apply dyadic_summable F (fun i => C * (i : ℝ) ^ (-(3 / 2 : ℝ))) _ _ hF hsmall
  · exact (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).mul_left C
  · exact fun _ => mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end MooreDensity
