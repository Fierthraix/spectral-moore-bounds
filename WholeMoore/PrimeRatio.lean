module

public import SparseTransfer

/-!
# Relative densities among prime predecessors

For successful degrees restricted to prime predecessors 1 modulo 4
the proportion tends to one in the progression and one half among
all primes. Without the progression restriction this yields a lower
relative density of at least one half.
-/

@[expose] public section
noncomputable section
namespace MooreDensity

open Finset Filter Asymptotics Boundary
open scoped Classical Topology

/-- Successful predecessors as a proportion of all primes, with the
success count restricted to the progression 1 modulo 4. -/
theorem prime_ratio {F : ℕ → Prop} (h : Sparse (fun m => Odd m ∧ ¬F (2*m))) :
    Tendsto (fun X : ℕ => ((primeSuccesses F X).card : ℝ) / X.primeCounting)
      atTop (𝓝 (1/2)) := by
  have hπ : Tendsto (fun X : ℕ => (X.primeCounting : ℝ) * Real.log X / X) atTop (𝓝 1) := by
    have hne : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact (div_pos (by linarith) (Real.log_pos hx)).ne'
    apply (((isEquivalent_iff_tendsto_one hne).mp Nat.isEquivalent_primeCounting).comp
      tendsto_natCast_atTop_atTop).congr
    intro X
    simp only [Function.comp_apply,Pi.div_apply,Nat.floor_natCast,div_div_eq_mul_div]
  have ht := (prime_half h).div hπ one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1] with X hx
  have hlog := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  rw [Pi.div_apply,mul_div_assoc _ (Real.log X) (X:ℝ),mul_div_assoc _ (Real.log X) (X:ℝ)]
  exact mul_div_mul_right _ _ (show Real.log X / X ≠ 0 by positivity)

/-- Almost all prime predecessors 1 modulo 4 give successful degrees. -/
theorem prime_progression_ratio {F : ℕ → Prop} (h : Sparse (fun m => Odd m ∧ ¬F (2*m))) :
    Tendsto (fun X : ℕ => ((primeSuccesses F X).card : ℝ) /
      ((X.primesLE.filter (fun q => q%4=1)).card:ℝ)) atTop (𝓝 1) := by
  have htrue : Sparse (fun m => Odd m ∧ ¬True) := by
    unfold Sparse
    have he (X : ℕ) : selected (fun m => Odd m ∧ ¬True) X = ∅ := by
      ext q; simp [selected]
    simp only [he,card_empty,Nat.cast_zero]
    exact isLittleO_zero _ _
  have he (X : ℕ) : primeSuccesses (fun _ => True) X = X.primesLE.filter (fun q => q%4=1) := by
    ext q
    rw [mem_primeSuccesses,mem_filter,Nat.mem_primesLE]
    exact ⟨fun hh => ⟨⟨hh.2.1,hh.2.2.1⟩,hh.2.2.2.1⟩,
      fun hh => ⟨hh.1.2.one_le,hh.1.1,hh.1.2,hh.2,trivial⟩⟩
  have h0 : (1:ℝ)/2 ≠ 0 := by norm_num
  have ht := (prime_half h).div (prime_half (F:=fun _ => True) htrue) h0
  rw [div_self h0] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1] with X hx
  have hlog := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  rw [Pi.div_apply,he,mul_div_assoc _ (Real.log X) (X:ℝ),mul_div_assoc _ (Real.log X) (X:ℝ)]
  exact mul_div_mul_right _ _ (show Real.log X / X ≠ 0 by positivity)

/-- Lower relative density among all prime predecessors. -/
theorem prime_lower {F : ℕ → Prop} (h : Sparse (fun m => Odd m ∧ ¬F (2*m))) :
    (1:ℝ)/2 ≤ liminf (fun X : ℕ =>
      ((X.primesLE.filter (fun q => F (q+1))).card:ℝ) / X.primeCounting) atTop := by
  have hr := prime_ratio h
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun X : ℕ =>
      ((X.primesLE.filter (fun q => F (q+1))).card:ℝ) / X.primeCounting) := by
    refine ⟨1, eventually_map.mpr (Eventually.of_forall fun X => ?_)⟩
    apply div_le_one_of_le₀ _ (by positivity)
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Nat.cast_le.mpr (card_filter_le _ _)
  rw [← hr.liminf_eq]
  apply liminf_le_liminf _ hr.isBoundedUnder_ge hb.isCoboundedUnder_ge
  refine Eventually.of_forall fun X => ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  obtain ⟨_,hu,hp,_,hF⟩ := mem_primeSuccesses.mp hq
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hu,hp⟩,hF⟩

end MooreDensity
end
