module

public import DyadicBoxes

/-! Passing from one dyadic diagonal to all smaller diagonals. -/

@[expose] public section

namespace MooreDensity

open Filter Topology Finset

private theorem summable_kernel :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * ((2 : ℝ)⁻¹) ^ k) := by
  have h : ‖(2 : ℝ)⁻¹‖ < 1 := by norm_num
  simpa only [pow_one, add_mul, one_mul] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 h).add (summable_geometric_of_norm_lt_one h)

/-- If the contribution on each dyadic diagonal is little-oh at its own
scale, so is the aggregate over all smaller diagonals. -/
theorem dyadic_series (D : ℕ → ℝ) (hD : ∀ n, 0 ≤ D n) (h0 : D 0 = 0)
    (h : Tendsto (fun n : ℕ => ((n : ℝ) / 2 ^ n) * D n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((n : ℝ) / 2 ^ n) * ∑ j ∈ range (n + 1), D j) atTop (𝓝 0) := by
  let w (n : ℕ) := ((n : ℝ) / 2 ^ n) * D n
  let r (k : ℕ) := ((k : ℝ) + 1) * ((2 : ℝ)⁻¹) ^ k
  let f (n k : ℕ) := r k * w (n - k)
  have hw (n : ℕ) : 0 ≤ w n := mul_nonneg (by positivity) (hD n)
  have hr (k : ℕ) : 0 ≤ r k := by unfold r; positivity
  obtain ⟨C, hC⟩ := h.bddAbove_range
  have hd (n k : ℕ) : ‖f n k‖ ≤ C * r k := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hr k) (hw (n - k))), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC (Set.mem_range_self _)) (hr k)
  have ht (k : ℕ) : Tendsto (fun n => f n k) atTop (𝓝 0) := by
    have ht := (h.comp (tendsto_sub_atTop_nat k)).const_mul (r k)
    rw [mul_zero] at ht
    exact ht
  have hlim := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0)
    (summable_kernel.mul_left C) ht (Eventually.of_forall hd)
  rw [tsum_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · intro n
    exact mul_nonneg (by positivity) (sum_nonneg fun j _ => hD j)
  · intro n
    change (n : ℝ) / 2 ^ n * ∑ j ∈ range (n + 1), D j ≤ ∑' k, f n k
    have hz (k : ℕ) (hk : k ∉ range (n + 1)) : f n k = 0 := by
      rw [mem_range] at hk
      simp [f, w, show n - k = 0 by omega]
    rw [tsum_eq_sum hz, ← sum_range_reflect D (n + 1), Nat.add_sub_cancel, mul_sum]
    apply sum_le_sum
    intro k hk
    rw [mem_range] at hk
    by_cases hkn : n = k
    · subst k
      simp [f, w, h0]
    have hi : 1 ≤ n - k := by omega
    have he : n = k + (n - k) := by omega
    have hle : (n : ℝ) ≤ ((k : ℝ) + 1) * ((n - k : ℕ) : ℝ) := by
      have hnat : n ≤ (k + 1) * (n - k) := by
        rw [add_mul, one_mul]
        exact he.le.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right k hi) _)
      exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, ← he]
    calc
      _ ≤ (((k : ℝ) + 1) * ((n - k : ℕ) : ℝ)) / 2 ^ n * D (n - k) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle (by positivity)) (hD _)
      _ = f n k := by
        unfold f r w
        rw [hpow, inv_pow]
        ring

/-- From all dyadic scales to arbitrary upper cutoffs. -/
theorem dyadic_transfer (S : ℕ → ℝ) (hS : ∀ n, 0 ≤ S n)
    (h : Tendsto (fun n : ℕ => ((n : ℝ) / 2 ^ n) * S n) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (Real.log X / X) * S (Nat.log 2 X)) atTop (𝓝 0) := by
  have hlog : Tendsto (Nat.log 2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [eventually_ge_atTop (2 ^ n)] with X hX
    exact Nat.le_log_of_pow_le (by decide) hX
  have hlim := (h.comp hlog).const_mul 2
  rw [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_ge_atTop 1] with X hX
    exact mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hX))
      (Nat.cast_nonneg _)) (hS _)
  · filter_upwards [eventually_ge_atTop 2] with X hX
    let n := Nat.log 2 X
    have hn : 1 ≤ n := Nat.le_log_of_pow_le (by decide) (by simpa using hX)
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    have hlow : (2 : ℝ) ^ n ≤ X := by
      exact_mod_cast Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
    have hhigh : (X : ℝ) ≤ 2 ^ (n + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le
    have hle : Real.log X ≤ 2 * (n : ℝ) := by
      have h₁ := Real.log_le_log hXpos hhigh
      rw [Real.log_pow] at h₁
      have h₂ : Real.log 2 ≤ 1 := by
        simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2))
      exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (n + 1))).trans
        (by rw [mul_one]; exact_mod_cast (show n + 1 ≤ 2 * n by omega)))
    change Real.log X / X * S n ≤ 2 * ((n : ℝ) / 2 ^ n * S n)
    rw [← mul_assoc, ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_right
      (div_le_div₀ (by positivity) hle (by positivity) hlow) (hS _)

end MooreDensity
