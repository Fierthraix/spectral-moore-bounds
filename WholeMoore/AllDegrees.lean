module

public import DegreeGap
public import GapSum

/-!
# A near-linear gap below the universal bound for almost all integer degrees
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open Finset Filter
open scoped Topology Classical

theorem short_count (X T : ℕ) :
    (shortGaps X T).card ≤ ∑ w ∈ Ioc T X, ∑ u ∈ Icc 1 X, X/(w^2*u) := by
  let S (w u v : ℕ) := (shortGaps X T).filter (records w u v)
  let B (w u : ℕ) := (Icc 1 (X/(w^2*u))).biUnion (S w u)
  let C (w : ℕ) := (Icc 1 X).biUnion (B w)
  have hi : shortGaps X T ⊆ (Ioc T X).biUnion C := by
    intro k hk
    obtain ⟨w,hw,u,hu,v,hv,h⟩ := gap_record hk
    exact mem_biUnion.mpr ⟨w,hw,mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr
      ⟨v,hv,mem_filter.mpr ⟨hk,h⟩⟩⟩⟩
  apply le_trans ((card_le_card hi).trans card_biUnion_le)
  apply sum_le_sum
  intro w _
  apply le_trans (card_biUnion_le (t:= B w))
  apply sum_le_sum
  intro u hu
  have hu₁ := (mem_Icc.mp hu).1
  apply le_trans (card_biUnion_le (t:=S w u))
  calc
    _ ≤ ∑ _v ∈ Icc 1 (X/(w^2*u)), 1 := by
      apply sum_le_sum
      intro v hv
      have hv₁ := (mem_Icc.mp hv).1
      apply card_le_one.mpr
      intro k hk l hl
      exact records_unique (Nat.mul_pos hu₁ hv₁) (mem_filter.mp hk).2 (mem_filter.mp hl).2
    _ = _ := by simp [Nat.card_Icc]

/-- Explicit frequency bound across all degrees. -/
theorem gap_frequency (X T : ℕ) :
    ((shortGaps X T).card : ℝ) ≤ 2*(X:ℝ)*(1+Real.log X)/((T:ℝ)+1) :=
  (Nat.cast_le.mpr (short_count X T)).trans (gap_sum X T)

/-- A vanishing proportion when T grows faster than log X. -/
theorem gap_density {T : ℕ → ℕ}
    (hT : Tendsto (fun X : ℕ => (1+Real.log X)/((T X:ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((shortGaps X (T X)).card:ℝ)/X) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (gap_vanish hT)
  · intro X
    positivity
  · exact fun X => div_le_div_of_nonneg_right (gap_frequency X _) (by positivity)

end
end MooreDensity

