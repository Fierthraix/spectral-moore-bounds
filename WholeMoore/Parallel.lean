module

public import PlaneEdges

/-! The parallel axiom for the completed affine blocks and their two deletions. -/

@[expose] public section

namespace MooreGeometry

open Finset SharpMoore

variable {V : Type} [DecidableEq V] {P : Finset V} {L : Finset (Finset V)} {k : ℕ}

/-- A point pencil. -/
def pencil (L : Finset (Finset V)) (x : V) : Finset (Finset V) :=
  L.filter fun T => x ∈ T

theorem pencil_card (hk : 2 ≤ k) (hc : P.card = k ^ 2) (D : PlaneBlocks P L k)
    {x : V} (hx : x ∈ P) : (pencil L x).card = k + 1 := by
  have he : (pencil L x).biUnion (fun T => T.erase x) = P.erase x := by
    ext y
    constructor
    · intro h
      obtain ⟨T, ht, hy⟩ := mem_biUnion.mp h
      obtain ⟨hne, hy⟩ := mem_erase.mp hy
      exact mem_erase.mpr ⟨hne, (D.lines T (mem_filter.mp ht).1).1 hy⟩
    · intro h
      obtain ⟨hne, hy⟩ := mem_erase.mp h
      obtain ⟨T,⟨ht, hxt, hyt⟩,_⟩ := D.unique x hx y hy hne.symm
      exact mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨ht, hxt⟩, mem_erase.mpr ⟨hne, hyt⟩⟩
  have hd : (pencil L x : Set (Finset V)).PairwiseDisjoint (fun T => T.erase x) := by
    intro T hT U hU hne
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨hyx,hyt⟩ := mem_erase.mp hy
    have ht := mem_filter.mp hT
    have hu := mem_filter.mp hU
    exact hne ((D.unique x hx y ((D.lines T ht.1).1 hyt) hyx.symm).unique
      ⟨ht.1,ht.2,hyt⟩ ⟨hu.1,hu.2,(mem_erase.mp hy').2⟩)
  have ht (T : Finset V) (hm : T ∈ pencil L x) : (T.erase x).card = k - 1 := by
    rw [card_erase_of_mem (mem_filter.mp hm).2, (D.lines T (mem_filter.mp hm).1).2]
  apply Nat.mul_right_cancel (show 0 < k - 1 by omega)
  rw [← sum_const_nat ht, ← card_biUnion hd, he, card_erase_of_mem hx, hc]
  have hke : k - 1 + 1 = k := by omega
  apply (Nat.sub_eq_iff_eq_add (by nlinarith : 1 ≤ k ^ 2)).mpr
  nlinarith [congrArg (fun i : ℕ => (k + 1) * i) hke]

/-- The unique parallel through a point outside a line. -/
theorem parallel_axiom (hk : 2 ≤ k) (hc : P.card = k ^ 2) (D : PlaneBlocks P L k)
    {x : V} (hx : x ∈ P) {T : Finset V} (hT : T ∈ L) (hxt : x ∉ T) :
    ∃! B, B ∈ L ∧ x ∈ B ∧ Disjoint B T := by
  let S := pencil L x
  let H := S.filter (fun B => ¬Disjoint B T)
  have join (y : V) (hy : y ∈ T) : ∃ B, B ∈ L ∧ x ∈ B ∧ y ∈ B :=
    (D.unique x hx y ((D.lines T hT).1 hy) (fun h => hxt (h ▸ hy))).exists
  choose f hf using join
  have hcard : T.card = H.card := by
    refine card_bij f ?_ ?_ ?_
    · intro y hy
      obtain ⟨hb,hxb,hyb⟩ := hf y hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb,hxb⟩,not_disjoint_iff.mpr ⟨y,hyb,hy⟩⟩
    · intro y hy z hz he
      by_contra hne
      obtain ⟨hb,hxb,hyb⟩ := hf y hy
      have hzb : z ∈ f y hy := he.symm ▸ (hf z hz).2.2
      have he' : f y hy = T := (D.unique y ((D.lines T hT).1 hy)
        z ((D.lines T hT).1 hz) hne).unique ⟨hb,hyb,hzb⟩ ⟨hT,hy,hz⟩
      exact hxt (he' ▸ hxb)
    · intro B hB
      obtain ⟨hb,hd⟩ := mem_filter.mp hB
      obtain ⟨y,hyb,hy⟩ := not_disjoint_iff.mp hd
      have he := D.unique x hx y ((D.lines T hT).1 hy) (fun h => hxt (h ▸ hy))
      exact ⟨y,hy,he.unique (hf y hy) ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2,hyb⟩⟩
  have hrest : (S.filter (fun B => Disjoint B T)).card = 1 := by
    have hsum : (S.filter (fun B => Disjoint B T)).card + H.card = S.card :=
      card_filter_add_card_filter_not _
    have hs : S.card = k + 1 := pencil_card hk hc D hx
    have ht := (D.lines T hT).2
    omega
  obtain ⟨B,hB⟩ := card_eq_one.mp hrest
  have hm (U : Finset V) : (U ∈ L ∧ x ∈ U ∧ Disjoint U T) ↔ U = B := by
    rw [← mem_singleton, ← hB]
    simp only [S,pencil,mem_filter,and_assoc]
  exact ⟨B, (hm B).mpr rfl, fun U hu => (hm U).mp hu⟩

/-- A full parallel class including its distinguished line. -/
def direction (L : Finset (Finset V)) (T : Finset V) : Finset (Finset V) :=
  L.filter fun B => B = T ∨ Disjoint B T

/-- The data needed for either type of deletion. The lines outside C stay full,
and each retained point in Y loses one incident line. -/
structure Deletion (P : Finset V) (L : Finset (Finset V)) (k : ℕ)
    (Y : Finset V) (C : Finset (Finset V)) : Prop where
  degree : 2 ≤ k
  size : P.card = k ^ 2
  blocks : PlaneBlocks P L k
  many : k < Y.card
  retained : Y ⊆ P
  removed : C ⊆ L
  unique : ∀ x ∈ Y, ∃! B, B ∈ C ∧ x ∈ B
  full : ∀ B ∈ L \ C, B ⊆ Y

theorem delete_direction (hk : 2 ≤ k) (hc : P.card = k ^ 2) (D : PlaneBlocks P L k)
    {T : Finset V} (hT : T ∈ L) : Deletion P L k P (direction L T) := by
  refine ⟨hk,hc,D,by rw [hc]; nlinarith, Subset.rfl, filter_subset _ _, ?_,
    fun B hB => (D.lines B (mem_sdiff.mp hB).1).1⟩
  intro x hx
  by_cases hxt : x ∈ T
  · refine ⟨T, ⟨mem_filter.mpr ⟨hT,Or.inl rfl⟩, hxt⟩, ?_⟩
    rintro B ⟨hb,hxb⟩
    exact (mem_filter.mp hb).2.resolve_right fun hd => disjoint_left.mp hd hxb hxt
  · obtain ⟨B,⟨hb,hxb,hd⟩,hu⟩ := parallel_axiom hk hc D hx hT hxt
    refine ⟨B, ⟨mem_filter.mpr ⟨hb, Or.inr hd⟩, hxb⟩, ?_⟩
    rintro U ⟨hu',hxu⟩
    obtain ⟨hL,hdis⟩ := mem_filter.mp hu'
    exact hu U ⟨hL,hxu,hdis.resolve_left fun he => hxt (he ▸ hxu)⟩

theorem delete_pencil (hk : 2 ≤ k) (hc : P.card = k ^ 2) (D : PlaneBlocks P L k)
    {o : V} (ho : o ∈ P) : Deletion P L k (P.erase o) (pencil L o) := by
  refine ⟨hk,hc,D,?_,erase_subset _ _,filter_subset _ _,?_,?_⟩
  · rw [card_erase_of_mem ho, hc]
    have : k + 1 < k ^ 2 := by nlinarith
    omega
  · intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    obtain ⟨B,⟨hb,hob,hxb⟩,hu⟩ := D.unique o ho x hx hne.symm
    refine ⟨B,⟨mem_filter.mpr ⟨hb,hob⟩,hxb⟩,?_⟩
    rintro U ⟨hU,hxU⟩
    exact hu U ⟨(mem_filter.mp hU).1,(mem_filter.mp hU).2,hxU⟩
  · intro B hB x hx
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hB
    exact mem_erase.mpr ⟨fun he => hn (mem_filter.mpr ⟨hb,he ▸ hx⟩), (D.lines B hb).1 hx⟩

end MooreGeometry
