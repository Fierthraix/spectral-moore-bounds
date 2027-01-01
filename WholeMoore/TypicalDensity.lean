module

public import TypicalCover
public import FixedProgressions

/-!
# The Pythagorean alternative and quantitative deficit theorem
-/

@[expose] public section
namespace MooreDensity.DetBox
noncomputable section


open SharpMoore.General Finset Filter
open scoped Classical Topology

private theorem union_bound {S T : Finset ℕ} {a b : ℝ}
    (hs : (S.card:ℝ) ≤ a) (ht : (T.card:ℝ) ≤ b) :
    ((S ∪ T).card:ℝ) ≤ a+b := by
  apply le_trans (Nat.cast_le.mpr (card_union_le S T))
  rw [Nat.cast_add]
  exact add_le_add hs ht

theorem atypical_zero (F : ℕ) (hF : 1 ≤ F) : DensityZero (atypical F) := by
  apply tendsto_order.mpr
  refine ⟨fun z hz => Eventually.of_forall fun X => lt_of_lt_of_le hz (by positivity),?_⟩
  intro z hz
  let ε := z/8
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨C,hC,hfreq⟩ := frequency
  obtain ⟨T,hT⟩ := exists_nat_gt (C/ε)
  obtain ⟨M,hM⟩ := tail_boxes (ε/F) (by positivity)
  have hY : 1 ≤ splitBound M T := by unfold splitBound; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hW : 1 ≤ wideBound M F := by unfold wideBound splitBound; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  filter_upwards [eventually_ge_atTop 1,wide_even_sparse.eventually (gt_mem_nhds hε),
    (rest_sparse _ hY).eventually (gt_mem_nhds hε),
    (rest_sparse _ hW).eventually (gt_mem_nhds hε)] with X hx h₁ h₂ h₃
  have hx' : 0 < (X:ℝ) := by positivity
  have h₄ : ((shortGaps X T).card:ℝ) ≤ ε*X := by
    apply (hfreq X T hx).trans
    rw [div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp hT
    nlinarith [mul_lt_mul_of_pos_right this hx']
  have h₅ : ((tailBoxes X M).card:ℝ) ≤ ε*X :=
    (hM X hx).trans (mul_le_mul_of_nonneg_right (div_le_self hε.le
      (by exact_mod_cast hF)) hx'.le)
  have h₆ : ((tailBoxes (F*X) M).card:ℝ) ≤ ε*X := by
    apply (hM _ (Nat.one_le_iff_ne_zero.mpr (by positivity))).trans
    rw [Nat.cast_mul]
    exact le_of_eq (by field_simp)
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (cover_atypical F M T X hF))) hx'.le)
  rw [div_lt_iff₀ hx']
  apply lt_of_le_of_lt (union_bound (union_bound (union_bound (union_bound
    (union_bound ((div_lt_iff₀ hx').mp h₁).le h₄) h₅) h₆)
    ((div_lt_iff₀ hx').mp h₂).le) ((div_lt_iff₀ hx').mp h₃).le)
  unfold ε
  nlinarith

theorem short_series (T : ℕ) :
    limsup (fun X : ℕ => ((shortGaps X T).card:ℝ)/X) atTop ≤ tripleBound T := by
  apply pyth_transfer T _ (natSelected (atypical 2)) _ (atypical_zero 2 (by decide))
  intro X k h
  obtain ⟨a,m,ha,ha',_,_,ht,hm,_⟩ := gap_with_tests h
  obtain ⟨hk,hx⟩ := mem_Icc.mp (mem_filter.mp h).1
  have hi : k ∈ Icc 1 X := mem_Icc.mpr ⟨by omega,hx⟩
  by_cases hv : k%4=3 ∧ Pythagorean k a
  · exact mem_union_left _ (mem_filter.mpr ⟨hi,a,hv.2,ht⟩)
  have h₂ := (Nat.mul_le_mul_right (k-a) (show 2 ≤ T+2 by omega)).trans ht
  exact mem_union_right _ (mem_natSelected.mpr ⟨hi,hk,a,ha.le,ha',by omega,hm,hv⟩)

theorem short_tiny (T : ℕ) :
    limsup (fun X : ℕ => ((shortGaps X T).card:ℝ)/X) atTop ≤ 49/10000000 :=
  (short_series T).trans (triple_bound_tiny T)

theorem short_decay (T : ℕ) :
    limsup (fun X : ℕ => ((shortGaps X T).card:ℝ)/X) atTop ≤
      (64/1350) / ((T:ℝ)+1)^(7/2:ℝ) :=
  (short_series T).trans (triple_bound_decay T)

end
end MooreDensity.DetBox

