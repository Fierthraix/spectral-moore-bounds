module

public import OwnScale
import all OwnScale

/-!
# Consequences of a uniform short-deficit estimate

The bound is an explicit input. The first result tests every degree against
the same cutoff T(X). The second uses T(k) at degree k. Both require only
divergence of T, with no regularity or monotonicity assumption.
-/

@[expose] public section
noncomputable section
namespace MooreDensity

open Finset Filter
open scoped Topology

theorem log_density {C : ℝ}
    (hbound : ∀ X T : ℕ, 0 < X → ((shortGaps X T).card:ℝ) ≤ C*X/((T:ℝ)+1))
    {T : ℕ → ℕ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun X : ℕ => ((shortGaps X (T X)).card:ℝ)/X) atTop (𝓝 0) := by
  have hT' : Tendsto (fun X : ℕ => (T X:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun X => (T X:ℝ)) (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hT)
  have hb := hT'.inv_tendsto_atTop.const_mul C
  rw [mul_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [eventually_gt_atTop 0] with X hX
    apply le_trans (div_le_div_of_nonneg_right (hbound X (T X) hX) (Nat.cast_nonneg _))
    change _ ≤ C*((T X:ℝ)+1)⁻¹
    exact le_of_eq (by field_simp)

theorem log_own_density {C : ℝ}
    (hbound : ∀ X T : ℕ, 0 < X → ((shortGaps X T).card:ℝ) ≤ C*X/((T:ℝ)+1))
    {T : ℕ → ℕ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun X : ℕ => ((ownGaps X T).card:ℝ)/X) atTop (𝓝 0) := by
  have ex (X : ℕ) : ∃ m : ℕ, X.sqrt < m ∧ ∀ k : ℕ, X.sqrt < k → T m ≤ T k := by
    let S := T '' Set.Ioi X.sqrt
    have hs : S.Nonempty := ⟨T (X.sqrt+1),X.sqrt+1, Nat.lt_succ_self _, rfl⟩
    obtain ⟨m,hm,he⟩ := Nat.sInf_mem hs
    exact ⟨m,hm,fun k hk => he.trans_le (Nat.sInf_le (s := S) ⟨k,hk,rfl⟩)⟩
  choose m hm hmin using ex
  have hmg := tendsto_atTop_mono (fun X => (hm X).le) sqrt_grows
  have hg := sqrt_small.add (log_density hbound (hT.comp hmg))
  rw [add_zero] at hg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
  · intro X
    positivity
  · intro X
    simp only [Function.comp_apply, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast own_bound X (m X) T (hmin X))
      (by positivity)

end MooreDensity
end
