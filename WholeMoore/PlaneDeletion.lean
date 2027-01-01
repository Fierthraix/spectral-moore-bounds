module

public import LiftSpectrum

/-! Both canonical deletions of an affine plane give spectral Moore witnesses. -/

@[expose] public section
noncomputable section

namespace MooreGeometry

open Finset SharpMoore ProjectiveMoore

variable {V : Type} [DecidableEq V] {P : Finset V} {L : Finset (Finset V)} {k : ℕ}
  {Y : Finset V} {C : Finset (Finset V)}

namespace Deletion

variable (D : Deletion P L k Y C)
include D

/-- The unique missing line at a retained point. -/
def label (i : Y) : Finset V := (D.unique i i.property).choose

private theorem label_mem (i : Y) : D.label i ∈ C ∧ i.val ∈ D.label i :=
  (D.unique i i.property).choose_spec.1

private theorem label_eq (i : Y) {T : Finset V} (h : T ∈ C) (hi : i.val ∈ T) :
    T = D.label i := (D.unique i i.property).unique ⟨h,hi⟩ (D.label_mem i)

private theorem others (i : Y) : ∃ t : Y, D.label i ≠ D.label t := by
  by_contra! heq
  have hsub : Y ⊆ D.label i := by
    intro y hy
    rw [heq ⟨y,hy⟩]
    exact (D.label_mem ⟨y,hy⟩).2
  have hs := card_le_card hsub
  rw [(D.blocks.lines _ (D.removed (D.label_mem i).1)).2] at hs
  exact (not_le_of_gt D.many) hs

private theorem row (i : Y) :
    ∑ B : ↥(L \ C), entry (fun x : Y => fun T : ↥(L \ C) => x.val ∈ T.val) i B = k := by
  have he : pencil (L \ C) i.val = (pencil L i.val).erase (D.label i) := by
    ext T
    simp only [pencil,mem_filter,mem_sdiff,mem_erase]
    constructor
    · rintro ⟨⟨ht,hn⟩,hi⟩
      exact ⟨fun e => hn (e.symm ▸ (D.label_mem i).1), ht,hi⟩
    · rintro ⟨hne,ht,hi⟩
      exact ⟨⟨ht,fun h => hne (D.label_eq i h hi)⟩, hi⟩
  have hm : D.label i ∈ pencil L i.val :=
    mem_filter.mpr ⟨D.removed (D.label_mem i).1, (D.label_mem i).2⟩
  change (∑ B : ↥(L \ C), if i.val ∈ B.val then (1 : ℝ) else 0) = k
  rw [sum_coe_sort _ (fun B => if i.val ∈ B then (1 : ℝ) else 0), sum_boole]
  change ((pencil (L \ C) i.val).card : ℝ) = k
  rw [he, card_erase_of_mem hm, pencil_card D.degree D.size D.blocks (D.retained i.property),
    Nat.add_sub_cancel]

private theorem col (B : ↥(L \ C)) :
    ∑ i : Y, entry (fun x : Y => fun T : ↥(L \ C) => x.val ∈ T.val) i B = k := by
  have he : Y.filter (fun y => y ∈ B.val) = B.val := by
    ext y
    rw [mem_filter]
    exact ⟨And.right, fun h => ⟨D.full _ B.property h,h⟩⟩
  change (∑ i : Y, if i.val ∈ B.val then (1 : ℝ) else 0) = k
  rw [sum_coe_sort _ (fun i => if i ∈ B.val then (1 : ℝ) else 0), sum_boole, he,
    (D.blocks.lines _ (mem_sdiff.mp B.property).1).2]

private theorem pair (i t : Y) :
    let R := fun x : Y => fun T : ↥(L \ C) => x.val ∈ T.val
    (∑ B : ↥(L \ C), entry R i B * entry R t B) =
      (if i = t then (k : ℝ) else 0) + 1 - (if D.label i = D.label t then 1 else 0) := by
  intro R
  by_cases he : i = t
  · subst t
    rw [ite_eq_left rfl, ite_eq_left rfl, add_sub_cancel_right]
    refine Eq.trans (sum_congr rfl ?_) (D.row i)
    intro B _
    change entry R i B * entry R i B = entry R i B
    unfold entry
    split <;> simp
  have hne : i.val ≠ t.val := fun h => he (Subtype.ext h)
  have hj := D.blocks.unique _ (D.retained i.property) _ (D.retained t.property) hne
  rw [ite_eq_right he, zero_add]
  by_cases hlabel : D.label i = D.label t
  · rw [ite_eq_left hlabel, sub_self]
    apply sum_eq_zero
    intro B _
    have hbad (hi : i.val ∈ B.val) (ht : t.val ∈ B.val) : False := by
      have hline : B.val = D.label i := hj.unique
        ⟨(mem_sdiff.mp B.property).1,hi,ht⟩
        ⟨D.removed (D.label_mem i).1, (D.label_mem i).2, hlabel.symm ▸ (D.label_mem t).2⟩
      exact (mem_sdiff.mp B.property).2 (hline.symm ▸ (D.label_mem i).1)
    by_cases hi : i.val ∈ B.val
    · have ht : t.val ∉ B.val := hbad hi
      simp [entry,R,ht]
    · simp [entry,R,hi]
  · rw [ite_eq_right hlabel, sub_zero]
    obtain ⟨B,⟨hb,hi,ht⟩,hu⟩ := hj
    have hn : B ∉ C := fun h => hlabel ((D.label_eq i h hi).symm.trans (D.label_eq t h ht))
    let B' : ↥(L \ C) := ⟨B,mem_sdiff.mpr ⟨hb,hn⟩⟩
    rw [sum_eq_single_of_mem B' (mem_univ _)]
    · simp [entry,R,B',hi,ht]
    · intro U _ hU
      by_cases hi' : i.val ∈ U.val
      · have ht' : t.val ∉ U.val := fun ht' =>
          hU (Subtype.ext (hu _ ⟨(mem_sdiff.mp U.property).1,hi',ht'⟩))
        simp [entry,R,ht']
      · simp [entry,R,hi']

/-- The actual incidence graph on the remaining points and lines supplies this order. -/
theorem witness : 2 * Y.card ∈ attainable k (Real.sqrt k) := by
  have hY : Nonempty ↥Y := by
    obtain ⟨x,hx⟩ := card_pos.mp ((Nat.zero_le k).trans_lt D.many)
    exact ⟨⟨x,hx⟩⟩
  let R := fun x : Y => fun T : ↥(L \ C) => x.val ∈ T.val
  have H : LiftData R D.label k :=
    ⟨by have := D.degree; omega, D.row, D.col, D.pair, D.others⟩
  simpa only [Fintype.card_coe] using H.witness

end Deletion

/-- A pencil deletion is a witness of order 2(k²−1). -/
theorem penultimate_of_plane (hk : 2 ≤ k) (H : AffineBlocks k) :
    2 * (k ^ 2 - 1) ∈ attainable k (Real.sqrt k) := by
  obtain ⟨V,_,_,P,L,hp,D⟩ := H
  obtain ⟨o,ho⟩ := card_pos.mp (show 0 < P.card by rw [hp]; positivity)
  have hw := (delete_pencil hk hp D ho).witness
  rwa [card_erase_of_mem ho, hp] at hw

/-- A direction deletion is a witness of order 2k². -/
theorem top_of_plane (hk : 2 ≤ k) (H : AffineBlocks k) :
    2 * k ^ 2 ∈ attainable k (Real.sqrt k) := by
  obtain ⟨V,_,_,P,L,hp,D⟩ := H
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < P.card by rw [hp]; nlinarith)
  obtain ⟨T,⟨ht,_,_⟩,_⟩ := D.unique x hx y hy hne
  have hw := (delete_direction hk hp D ht).witness
  rwa [hp] at hw

theorem penultimate_iff (hk : 17 ≤ k) :
    2 * (k ^ 2 - 1) ∈ attainable k (Real.sqrt k) ↔ AffineBlocks k :=
  ⟨of_penultimate hk, penultimate_of_plane (by omega)⟩

theorem top_iff (hk : 17 ≤ k) :
    2 * k ^ 2 ∈ attainable k (Real.sqrt k) ↔ AffineBlocks k :=
  ⟨of_top hk, top_of_plane (by omega)⟩

/-- The top order is the maximum exactly when the smaller edge case is attainable. -/
theorem maximum_iff_penultimate (hk : 17 ≤ k) :
    IsGreatest (attainable k (Real.sqrt k)) (2 * k ^ 2) ↔
      2 * (k ^ 2 - 1) ∈ attainable k (Real.sqrt k) := by
  refine ⟨fun h => (penultimate_iff hk).mpr ((top_iff hk).mp h.1), fun h => ?_⟩
  refine ⟨(top_iff hk).mpr ((penultimate_iff hk).mp h), ?_⟩
  rintro n ⟨W,fw,G,dg,hc,hg,hs,rfl⟩
  have := hc.nonempty
  exact square_root_order G k (by omega) hg hs

/-- A universal gap independent of any prime or plane existence assumption. -/
theorem never_penultimate (hk : 17 ≤ k) :
    ¬IsGreatest (attainable k (Real.sqrt k)) (2 * (k ^ 2 - 1)) := by
  intro h
  have hmax := (maximum_iff_penultimate hk).mpr h.1
  have := h.2 hmax.1
  have : 1 ≤ k ^ 2 := by nlinarith
  omega

end MooreGeometry
end
