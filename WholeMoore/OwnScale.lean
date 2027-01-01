module

public import AllDegrees

/-!
# The near-linear gap at each degree's own scale

The minimum of the cutoffs past √X is attained at some index m > √X.
Since log X ≤ 2 log m, this minimum is still superlogarithmic in X.
No monotonicity of the individual cutoffs is needed.
-/

@[expose] public section
noncomputable section
namespace MooreDensity

open SharpMoore.General Finset Filter
open scoped Topology Classical

/-- Short strictly positive deficits, tested at the degree itself. -/
def ownGaps (X : ℕ) (T : ℕ → ℕ) : Finset ℕ :=
  (Icc 17 X).filter fun k => ∃ n, IsGreatest (sortedOrders k (Real.sqrt k)) n ∧
    n < 2*k^2 ∧ (T k+2)*(2*k^2-n) ≤ 2*k

private theorem sqrt_grows : Tendsto Nat.sqrt atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (n*n)] with X hX
  exact Nat.le_sqrt.mpr hX

private theorem sqrt_small :
    Tendsto (fun X : ℕ => (X.sqrt:ℝ) / X) atTop (𝓝 0) := by
  have h : Tendsto (fun X : ℕ => (X.sqrt:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp sqrt_grows
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.inv_tendsto_atTop
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [eventually_gt_atTop 0] with X hX
    have hp := Nat.sqrt_pos.mpr hX
    change (X.sqrt:ℝ) / X ≤ (X.sqrt:ℝ)⁻¹
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast Nat.sqrt_le X

private theorem own_bound (X m : ℕ) (T : ℕ → ℕ)
    (hmin : ∀ k : ℕ, X.sqrt < k → T m ≤ T k) :
    (ownGaps X T).card ≤ X.sqrt + (shortGaps X (T m)).card := by
  have hsub : ownGaps X T ⊆ Icc 1 X.sqrt ∪ shortGaps X (T m) := by
    intro k hk
    obtain ⟨hi,n,hm,hn,ht⟩ := mem_filter.mp hk
    rcases le_or_gt k X.sqrt with h|h
    · exact mem_union_left _ (mem_Icc.mpr ⟨le_trans (by decide) (mem_Icc.mp hi).1,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,n,hm,hn,
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hmin k h) 2)).trans ht⟩)
  simpa [Nat.card_Icc] using (card_le_card hsub).trans (card_union_le _ _)

private theorem index_limit {T m : ℕ → ℕ}
    (hT : Tendsto (fun X : ℕ => (1+Real.log X)/((T X:ℝ)+1)) atTop (𝓝 0))
    (hm : ∀ X, X.sqrt < m X) :
    Tendsto (fun X : ℕ => (1+Real.log X)/((T (m X):ℝ)+1)) atTop (𝓝 0) := by
  have hg : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun X => (hm X).le) sqrt_grows
  have hb := (hT.comp hg).const_mul (2:ℝ)
  rw [mul_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · filter_upwards [eventually_ge_atTop 1] with X hX
    have hl := Real.log_nonneg (show 1 ≤ (X:ℝ) by exact_mod_cast hX)
    positivity
  · filter_upwards [eventually_gt_atTop 0] with X hX
    have hle : (X:ℝ) ≤ (m X:ℝ)^2 := by
      exact_mod_cast (Nat.lt_succ_sqrt' X).le.trans (Nat.pow_le_pow_left (hm X) 2)
    have hl := Real.log_le_log (show 0 < (X:ℝ) by positivity) hle
    rw [Real.log_pow, Nat.cast_ofNat] at hl
    change _ ≤ 2*((1 + Real.log (m X))/((T (m X):ℝ)+1))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Superlogarithmic cutoffs at the individual degrees imply zero density
of short positive deficits, with no regularity hypothesis on the cutoffs. -/
theorem own_density {T : ℕ → ℕ}
    (hT : Tendsto (fun X : ℕ => (1+Real.log X)/((T X:ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((ownGaps X T).card:ℝ)/X) atTop (𝓝 0) := by
  have ex (X : ℕ) : ∃ m : ℕ, X.sqrt < m ∧ ∀ k : ℕ, X.sqrt < k → T m ≤ T k := by
    let S := T '' Set.Ioi X.sqrt
    have hs : S.Nonempty := ⟨T (X.sqrt+1),X.sqrt+1, Nat.lt_succ_self _, rfl⟩
    obtain ⟨m,hm,he⟩ := Nat.sInf_mem hs
    exact ⟨m,hm,fun k hk => he.trans_le (Nat.sInf_le (s := S) ⟨k,hk,rfl⟩)⟩
  choose m hm hmin using ex
  have hg := sqrt_small.add (gap_density (T := fun X => T (m X)) (index_limit hT hm))
  rw [add_zero] at hg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
  · intro X
    positivity
  · intro X
    simp only [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast own_bound X (m X) T (hmin X))
      (by positivity)

/-- The choice of the integer part of log² at each degree. -/
theorem own_log_sq :
    Tendsto (fun X : ℕ => ((ownGaps X (fun k => ⌊(Real.log k)^2⌋₊)).card:ℝ)/X)
      atTop (𝓝 0) := by
  apply own_density
  have hl : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb := hl.inv_tendsto_atTop.const_mul (2:ℝ)
  rw [mul_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · filter_upwards [hl.eventually (eventually_gt_atTop 0)] with X hX
    positivity
  · filter_upwards [hl.eventually (eventually_gt_atTop 1)] with X hX
    have hx : 0 < Real.log X := zero_lt_one.trans hX
    change (1+Real.log X)/((⌊(Real.log X)^2⌋₊:ℝ)+1) ≤ 2*(Real.log X)⁻¹
    calc
      _ ≤ (2 * Real.log X)/(Real.log X)^2 := by
        exact div_le_div₀ (by positivity) (by linarith) (by positivity)
          (Nat.lt_floor_add_one _).le
      _ = _ := by field_simp

end MooreDensity
end
