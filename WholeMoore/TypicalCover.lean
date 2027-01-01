module

public import EucBalance
public import SplitGaps
public import WideSplit
public import WideEven
public import FixedDensity
public import TypicalTop

/-!
# Classifying all linearly large excesses over the projective threshold
-/

@[expose] public section
namespace MooreDensity.DetBox
noncomputable section


open SharpMoore.General Finset Filter
open scoped Classical Topology

def atypical (F k : ℕ) : Prop :=
  17 ≤ k ∧ ∃ a : ℕ, 1 ≤ a ∧ a < k-1 ∧ k ≤ F*a ∧
    IsGreatest (sortedOrders k (Real.sqrt k)) (2*(k*(k-1)+a)) ∧
    ¬(k%4=3 ∧ Pythagorean k a)

def rest (Y X : ℕ) := natSelected (fixedBad Y) X ∪ Euclid.box Y X

theorem rest_sparse (Y : ℕ) (hy : 1 ≤ Y) :
    Tendsto (fun X : ℕ => ((rest Y X).card:ℝ)/X) atTop (𝓝 0) := by
  have h := (fixed_density Y).add (Euclid.balanced Y hy)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => by positivity) ?_
  intro X
  dsimp only
  rw [←add_div,←Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le _ _)) (by positivity)

theorem in_rest {Y X k a b u y v x : ℕ} (hi : k ∈ Icc 1 X) (G : Grid k a b u y v x)
    (h : ¬(k%4=3 ∧ Pythagorean k a))
    (hs : (x ≤ Y ∧ v ≤ Y) ∨ (y ≤ Y ∧ u ≤ Y) ∨ (u+v ≤ Y*X.sqrt ∧ y ≤ Y*u ∧ x ≤ Y*v)) :
    k ∈ rest Y X := by
  rw [rest,mem_union,mem_natSelected,Euclid.box,mem_filter]
  rcases or_assoc.mpr hs with hp|ht
  · exact Or.inl ⟨hi,a,b,u,y,v,x,G,hp,h⟩
  · exact Or.inr ⟨hi,a,b,u,y,v,x,G,ht⟩

theorem cover_atypical (F M T X : ℕ) (hF : 1 ≤ F) :
    natSelected (atypical F) X ⊆ wideEven X ∪ shortGaps X T ∪ tailBoxes X M ∪
      tailBoxes (F*X) M ∪ rest (splitBound M T) X ∪ rest (wideBound M F) X := by
  intro k hk
  obtain ⟨hi,hk,a,ha,ha',hlo,hm,hn⟩ := mem_natSelected.mp hk
  have hx := (mem_Icc.mp hi).2
  have he : k*(k-1)+k=k^2 := by rw [← mul_add_one,Nat.sub_add_cancel (by omega),sq]
  by_cases hv : k ∈ wideEven X
  · simp only [mem_union,hv,true_or]
  have ho : Odd a ∧ Odd (k*(k-1)/a+1) := by
    rw [← Nat.not_even_iff_odd,← Nat.not_even_iff_odd,← not_or]
    exact fun hf => hv (mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,hx⟩,a,ha,ha',hm,hf⟩)
  simp only [mem_union]
  by_cases hhi : a ≤ k-a
  · rcases wide_split M hF hk hx ha ha' hlo hhi ho.1 ho.2 hm with ht|⟨b,u,y,v,x,G,_,hs⟩
    · exact .inl (.inl (.inr ht))
    right
    apply in_rest hi G hn
    rcases hs with h|h|⟨h,_,h₁,_,h₂⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h,h₁,h₂⟩)
  have hs : k ∈ shortGaps X 0 := mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,hx⟩,
    _,hm,by omega,by omega⟩
  left
  rcases split_gaps hs M T with h|h|h|⟨a',b,u,y,v,x,G,H,hr⟩
  · obtain ⟨_,a',H,h⟩ := mem_filter.mp h
    have := hm.unique H
    have h' : a'=a := by omega
    exact (hv (mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,hx⟩,a,ha,ha',hm,h' ▸ h⟩)).elim
  · exact .inl (.inl (.inl (.inr h)))
  · exact .inl (.inl (.inr h))
  · have := hm.unique H
    have h' : a'=a := by omega
    subst a'
    right
    apply in_rest hi G hn
    rcases hr with h|h|⟨h,_,h₁,_,h₂⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h,h₁,h₂⟩)

end
end MooreDensity.DetBox

