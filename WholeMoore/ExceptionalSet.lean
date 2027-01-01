module

public import OddLittle
public import UniformBox
public import EvenLittle
public import PrimeRatio

/-!
# The exact graph-theoretic conclusion fails only on a sparse set
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open SharpMoore.General Finset Filter Asymptotics Boundary
open scoped Classical Topology

/-- The exact maximum for ordinary ordered second eigenvalue on the whole interval. -/
def Exact (k : ℕ) : Prop := 17 ≤ k ∧
  ∀ b : ℝ, Real.sqrt ((k:ℝ)-1) ≤ b → b ≤ Real.sqrt k →
    IsGreatest (sortedOrders k b) (2*(k*(k-1)+1))

theorem failures_subset (X : ℕ) :
    selected (fun m => Odd m ∧ ¬Exact (2*m)) X ⊆
    (range 9 ∪ evenExceptions X) ∪ selected (fun m => ¬edgeFree m) X ∪ selected oddBad X := by
  intro m h
  simp only [selected,mem_filter] at h
  obtain ⟨h₁,hq,hm,hb⟩ := h
  have hx := (mem_Icc.mp h₁).2
  simp only [mem_union,mem_range,selected,mem_filter]
  by_contra! H
  obtain ⟨⟨⟨hs,he⟩,hd⟩,ho⟩ := H
  have hed : edgeFree m := hd h₁ hq
  have hod : ¬oddBad m := fun h => ho h₁ hq h
  have hsize : 9 ≤ m := by omega
  exact hb ⟨by omega,fun _ => sorted_plateau (by omega)
    (outside_exceptions hsize hm hq hed hx he hod)⟩

theorem sparse_failure : Sparse (fun m => Odd m ∧ ¬Exact (2*m)) := by
  have hed := edge_sparse
  have hod := odd_little uniform_box
  unfold Sparse at hed hod ⊢
  have ht := ((even_little.const_mul_left (10:ℝ)).add hed).add hod
  refine IsBigO.trans_isLittleO ?_ ht
  apply IsBigO.of_bound'
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with X hx
  have h3 : 3 ∈ evenExceptions X := mem_evenExceptions.mpr
    ⟨hx,1,1,1,by decide,by decide,by decide,by decide⟩
  have hpos := card_pos.mpr (show (evenExceptions X).Nonempty from ⟨3,h3⟩)
  have h := card_le_card (failures_subset X)
  have h₁ := card_union_le (range 9) (evenExceptions X)
  have h₂ := card_union_le (range 9 ∪ evenExceptions X) (selected (fun m => ¬edgeFree m) X)
  have h₃ := card_union_le ((range 9 ∪ evenExceptions X) ∪ selected (fun m => ¬edgeFree m) X)
    (selected oddBad X)
  rw [card_range] at h₁
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  exact_mod_cast (show (selected (fun m => Odd m ∧ ¬Exact (2*m)) X).card ≤
    10*(evenExceptions X).card + (selected (fun m => ¬edgeFree m) X).card +
    (selected oddBad X).card by omega)

end
end MooreDensity

