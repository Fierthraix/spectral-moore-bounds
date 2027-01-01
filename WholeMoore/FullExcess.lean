module

public import Typical
public import FullBracket

/-!
# A numerical upper density bound for every positive linear excess
-/

@[expose] public section
namespace MooreDensity.DetBox
noncomputable section


open SharpMoore.General MooreGeometry Finset Filter
open scoped Classical Topology

def linearExcess (F k : ℕ) : Prop :=
  17 ≤ k ∧ ∃ n, IsGreatest (sortedOrders k (Real.sqrt k)) n ∧
    n < 2*k^2 ∧ 2*(F*(k*(k-1))+k) ≤ F*n

theorem all_linear (F : ℕ) (hF : 1 ≤ F) :
    limsup (fun X : ℕ => ((natSelected (linearExcess F) X).card:ℝ)/X) atTop ≤
      1184935/1000000000 := by
  obtain ⟨c,h,_,hu⟩ := Full.full_bracket
  let H := fun k => 17 ≤ k ∧ ¬Typical F k
  have h' := h.add (show Tendsto (fun X : ℕ => ((natSelected H X).card:ℝ)/X)
      atTop (𝓝 0) from typical F hF)
  rw [add_zero] at h'
  have hb : IsBoundedUnder (· ≥ ·) atTop
      (fun X : ℕ => ((natSelected (linearExcess F) X).card:ℝ)/X) :=
    ⟨0,eventually_map.mpr (Eventually.of_forall fun X => by positivity)⟩
  apply le_trans _ hu
  rw [← h'.limsup_eq]
  apply limsup_le_limsup _ hb.isCoboundedUnder_le h'.isBoundedUnder_le
  refine Eventually.of_forall fun X => ?_
  have hsub : natSelected (linearExcess F) X ⊆
      (Icc 1 X).filter (fun k => ∃ a, Pythagorean k a) ∪ natSelected H X := by
    intro k hk
    obtain ⟨hi,hk,n,hm,hn,ha⟩ := mem_natSelected.mp hk
    by_cases ht : Typical F k
    · obtain ⟨n',hm',ht⟩ := ht
      rw [← hm.unique hm'] at ht
      rcases ht with ⟨h₁,_⟩|h₁|⟨_,a,_,_,_,_,h₁⟩
      · omega
      · omega
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,a,h₁⟩)
    exact mem_union_right _ (mem_natSelected.mpr ⟨hi,hk,ht⟩)
  rw [←add_div,←Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card hsub).trans (card_union_le _ _))) (by positivity)

end
end MooreDensity.DetBox

