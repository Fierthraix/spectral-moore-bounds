module

public import Truncation
public import PartitionRatio

/-!
# Excluding nonsquare compatible cell counts with no fixed size bound
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open Filter Finset
open scoped Classical Topology

/-- At square class size dividing k, the residue test for a compatible
odd number of cells must itself have a square cell count. -/
def cleanSquares (k : ℕ) : Prop :=
  ∀ a : ℕ, 0 < a → IsSquare a → a ∣ k → ∀ c : ℕ, c ≤ a → Odd c →
    partitionResidues a c k → IsSquare c

theorem unclean_negligible : negligible (fun q => ¬cleanSquares (q+1)) := by
  apply negligible_of_truncations (fun Y q => ∃ a ≤ Y^2, 0<a ∧ ∃ c ≤ a, Odd c ∧
    ¬IsSquare c ∧ partitionResidues a c (q+1)) (fun Y => partition_ratio (Y^2))
  intro Y q _ _ _ hq
  unfold cleanSquares at hq
  push Not at hq
  obtain ⟨a,ha,⟨r,hr⟩,hd,c,hc,ho,hp,hn⟩ := hq
  rcases le_or_gt r Y with h|h
  · exact Or.inl ⟨a,by rw [hr,←sq]; exact Nat.pow_le_pow_left h 2,
      ha,c,hc,ho,hn,hp⟩
  · exact Or.inr ⟨r,h,by rw [sq,←hr]; exact hd⟩

theorem complement_density {P : ℕ → Prop} (h : negligible (fun q => ¬P q)) :
    Tendsto (primeRatio P) atTop (𝓝 1) := by
  unfold negligible at h
  have hl := tendsto_const_nhds (x:=(1:ℝ)) |>.sub h
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with X hx
  have hc : ((X.primesLE.filter P).card:ℝ) +
      ((X.primesLE.filter (fun q => ¬P q)).card:ℝ) = X.primeCounting := by
    rw [← Nat.cast_add,card_filter_add_card_filter_not,Nat.primesLE_card_eq_primeCounting]
  have hx' : (X.primeCounting:ℝ) ≠ 0 := by positivity
  apply sub_eq_iff_eq_add.mpr
  unfold primeRatio
  rw [← add_div]
  refine (div_self hx').symm.trans ?_
  congr 1
  convert hc.symm using 3
  congr 1
  ext q
  simp

theorem restricted_negligible : negligible (fun q => ¬ Restricted (q+1)) := by
  apply negligible_of_upper
  have h := transfer_upper (P:=fun q => ¬Restricted (q+1)) (Q:=fun _ => False)
    fun _ _ hr _ hn => hn hr
  have he : primeRatio (fun _ => False) = fun _ => 0 := by funext; simp [primeRatio]
  rwa [he,limsup_const] at h

theorem clean_density :
    Tendsto (primeRatio (fun q => Restricted (q+1) ∧ cleanSquares (q+1))) atTop (𝓝 1) :=
  complement_density ((restricted_negligible.union unclean_negligible).mono fun _ =>
    not_and_or.mp)

end
end MooreDensity

