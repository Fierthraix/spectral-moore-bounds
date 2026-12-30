module

public import SharpClasses

/-!
# Completing the extremal graph to an affine plane
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]


/-- The constant block size and unique line axiom of a finite plane. -/
structure PlaneBlocks (P : Finset V) (L : Finset (Finset V)) (d : ℕ) : Prop where
  lines : ∀ T ∈ L, T ⊆ P ∧ T.card = d
  unique : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ∃! T, T ∈ L ∧ i ∈ T ∧ j ∈ T

def oldLines (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (oddSet G x).image (fun y => G.neighborFinset y)

def newLines (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (oddSet G x)ᶜ.image (twins G)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {s : ℝ}
variable (h : Setup G d s)
include h


omit h [Nonempty V] in
theorem old_common {x i j : V} {T : Finset V} (ht : T ∈ oldLines G x)
    (hi : i ∈ T) (hj : j ∈ T) :
    ∃ a ∈ common G i j, T = G.neighborFinset a := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp ht
  exact ⟨a,mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr
    ((G.mem_neighborFinset _ _).mp hi).symm,(G.mem_neighborFinset _ _).mpr
    ((G.mem_neighborFinset _ _).mp hj).symm⟩,rfl⟩

theorem new_common {x i j : V} {T : Finset V} (ht : T ∈ newLines G x)
    (hi : i ∈ T) (hj : j ∈ T) :
    T = twins G i ∧ j ∈ twins G i := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp ht
  have := twin_same h hi
  exact ⟨this.symm,by rwa [this]⟩

variable (hn : 2*d^2 ≤ Fintype.card V ∨ 17 ≤ d)
include hn

theorem old_through {x i j a : V} (hi : i ∈ (oddSet G x)ᶜ)
    (ha : a ∈ common G i j) :
    G.neighborFinset a ∈ oldLines G x ∧ i ∈ G.neighborFinset a ∧ j ∈ G.neighborFinset a := by
  obtain ⟨p,q⟩ := mem_inter.mp ha
  have pi := ((G.mem_neighborFinset _ _).mp p).symm
  have pj := ((G.mem_neighborFinset _ _).mp q).symm
  exact ⟨mem_image_of_mem _ ((flip_side h hn x pi).mpr (mem_compl.mp hi)),
    (G.mem_neighborFinset _ _).mpr pi,(G.mem_neighborFinset _ _).mpr pj⟩

theorem completed_unique {x i j : V} (hi : i ∈ (oddSet G x)ᶜ)
    (hj : j ∈ (oddSet G x)ᶜ) (e : i ≠ j) :
    ∃! T, T ∈ oldLines G x ∪ newLines G x ∧ i ∈ T ∧ j ∈ T := by
  have he : j ∉ oddSet G i := by rw [same_odd h hn (mem_compl.mp hi)]; exact mem_compl.mp hj
  have hc := common_or_class h e he
  by_cases ht : j ∈ twins G i
  · rw [ite_eq_left ht] at hc
    refine ⟨twins G i,⟨mem_union_right _ (mem_image_of_mem _ hi),self_twin h i,ht⟩,?_⟩
    rintro T ⟨hT,hiT,hjT⟩
    rcases mem_union.mp hT with o|u
    · obtain ⟨a,ha,_⟩ := old_common o hiT hjT
      exact ((card_pos.mpr ⟨a,ha⟩).ne' hc).elim
    · exact (new_common h u hiT hjT).1
  · rw [ite_eq_right ht] at hc
    obtain ⟨a,ha⟩ := card_eq_one.mp hc
    obtain ⟨ho,p,q⟩ := old_through h hn hi (show a ∈ common G i j by simp [ha])
    refine ⟨G.neighborFinset a,⟨mem_union_left _ ho,p,q⟩,?_⟩
    rintro T ⟨hT,hiT,hjT⟩
    rcases mem_union.mp hT with o|u
    · obtain ⟨b,hb,rfl⟩ := old_common o hiT hjT
      rw [ha,mem_singleton] at hb
      rw [hb]
    · exact (ht (new_common h u hiT hjT).2).elim

theorem old_size {x : V} {T : Finset V} (ht : T ∈ oldLines G x) :
    T ⊆ (oddSet G x)ᶜ ∧ T.card = d := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
  refine ⟨fun j hj => mem_compl.mpr ((flip_side h hn x ((G.mem_neighborFinset _ _).mp hj)).mp ha),?_⟩
  simp [h.reg a]

theorem completed_blocks (x : V) (he : Fintype.card V = 2*d^2) :
    PlaneBlocks (oddSet G x)ᶜ (oldLines G x ∪ newLines G x) d := by
  refine ⟨?_,fun _ hi _ hj e => completed_unique h hn hi hj e⟩
  intro T ht
  rcases mem_union.mp ht with o|u
  · exact old_size h hn o
  obtain ⟨a,ha,rfl⟩ := mem_image.mp u
  refine ⟨fun j hj => mem_compl.mpr ?_,?_⟩
  · rw [← same_odd h hn (mem_compl.mp ha)]
    exact twin_out hj
  · have := class_size h hn a
    omega

theorem projective_blocks (x : V) (he : Fintype.card V + 2*d = 2*d^2+2) :
    PlaneBlocks (oddSet G x)ᶜ (oldLines G x) d := by
  refine ⟨fun _ ht => old_size h hn ht,?_⟩
  intro i hi j hj e
  obtain ⟨T,⟨ht,p,q⟩,hu⟩ := completed_unique h hn hi hj e
  refine ⟨T,⟨?_,p,q⟩,fun Y hy => hu Y ⟨mem_union_left _ hy.1,hy.2⟩⟩
  rcases mem_union.mp ht with a|a
  · exact a
  · have hc : (twins G i).card ≤ 1 := by have := class_size h hn i; omega
    exact (e (card_le_one.mp hc i (self_twin h i) j (new_common h a p q).2)).elim

omit h hn in
theorem affine_completion (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hd : 9 ≤ d) (hg : G.IsRegularOfDegree d)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt d))
    (he : Fintype.card V = 2*d^2) (x : V) :
    (oddSet G x)ᶜ.card = d^2 ∧
      (∀ i j, G.Adj i j → (i ∈ oddSet G x ↔ j ∉ oddSet G x)) ∧
      PlaneBlocks (oddSet G x)ᶜ (oldLines G x ∪ newLines G x) d := by
  have hl : 2*(d:ℝ)*((d:ℝ)-1) < Fintype.card V := by
    have ht : Fintype.card V = 2*(d:ℝ)^2 := by exact_mod_cast he
    have hh : (9:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hp : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
  have h : Setup G d (Real.sqrt d) := ⟨hg,hs,hl,hd,Real.sq_sqrt (by positivity),hp⟩
  refine ⟨?_,fun _ _ => flip_side h (Or.inl he.ge) x,completed_blocks h (Or.inl he.ge) x he⟩
  have := side_size h (Or.inl he.ge) x
  have := card_compl_add_card (oddSet G x)
  omega

end
end SharpMoore
