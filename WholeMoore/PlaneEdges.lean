module

public import SharpCompletion
public import SpectralInterval

/-!
# The two highest orders force an affine plane

At the penultimate candidate one adjoins a single point to all point classes.
Here the extra label can be taken from the line side of the given vertex set.
-/

@[expose] public section

namespace MooreGeometry

open Finset SimpleGraph SharpMoore MooreGap ProjectiveMoore

/-- Existence of a 2-(k²,k,1) design on a finite point set. -/
def AffineBlocks (k : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (P : Finset V) (L : Finset (Finset V)),
    P.card = k ^ 2 ∧ PlaneBlocks P L k

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Keep old lines and extend the shorter blocks through a common point. -/
def grow (k : ℕ) (o : V) (T : Finset V) : Finset V :=
  if T.card = k then T else insert o T

omit [Fintype V] [Nonempty V] in
private theorem mem_grow {k : ℕ} {o i : V} {T : Finset V} (hi : i ≠ o) :
    i ∈ grow k o T ↔ i ∈ T := by
  unfold grow
  split <;> simp [hi]

/-- The explicit penultimate completion on an arbitrary choice of side. -/
theorem complete_penultimate (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hk : 17 ≤ k) (hg : G.IsRegularOfDegree k)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt k))
    (he : Fintype.card V = 2 * (k ^ 2 - 1)) (x o : V) (ho : o ∈ oddSet G x) :
    (insert o (oddSet G x)ᶜ).card = k ^ 2 ∧
    PlaneBlocks (insert o (oddSet G x)ᶜ)
      ((oldLines G x ∪ newLines G x).image (grow k o)) k := by
  have hk2 : 1 < k ^ 2 := by nlinarith
  have hl : 2*(k:ℝ)*((k:ℝ)-1) < Fintype.card V := by
    have ht : (Fintype.card V : ℝ) + 2 = 2*(k:ℝ)^2 := by
      exact_mod_cast (show Fintype.card V + 2 = 2 * k ^ 2 by omega)
    have hh : (17:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h : Setup G k (Real.sqrt k) :=
    ⟨hg, hs, hl, by omega, Real.sq_sqrt (by positivity), Real.sqrt_pos.mpr (by positivity)⟩
  have hn : 2 * k ^ 2 ≤ Fintype.card V ∨ 17 ≤ k := Or.inr hk
  let P := (oddSet G x)ᶜ
  let L := oldLines G x ∪ newLines G x
  have hO : o ∉ P := fun hm => mem_compl.mp hm ho
  have ho' (i : V) (hi : i ∈ P) : i ≠ o := fun e => hO (e ▸ hi)
  have hnew (T : Finset V) (ht : T ∈ newLines G x) : T ⊆ P ∧ T.card + 1 = k := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    constructor
    · intro j hj
      apply mem_compl.mpr
      rw [← same_odd h hn (mem_compl.mp ha)]
      exact twin_out hj
    · have := class_size h hn a
      omega
  have hto (i : V) (hi : i ∈ P) :
      ∃! T, T ∈ L.image (grow k o) ∧ o ∈ T ∧ i ∈ T := by
    have hti : twins G i ∈ newLines G x := mem_image_of_mem _ hi
    have hgo : grow k o (twins G i) = insert o (twins G i) :=
      ite_eq_right (by have := (hnew _ hti).2; omega)
    refine ⟨grow k o (twins G i), ⟨mem_image_of_mem _ (mem_union_right _ hti), ?_,
      (mem_grow (ho' i hi)).mpr (self_twin h i)⟩, ?_⟩
    · rw [hgo]
      exact mem_insert_self _ _
    · rintro T ⟨hT, hot, hit⟩
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hT
      rcases mem_union.mp hB with hold|hc
      · obtain ⟨hsub,hsize⟩ := old_size h hn hold
        rw [grow, ite_eq_left hsize] at hot
        exact (hO (hsub hot)).elim
      · have hiB := (mem_grow (ho' i hi)).mp hit
        exact congrArg (grow k o) (new_common h hc hiB hiB).1
  refine ⟨?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hO]
    unfold P
    have := side_size h hn x
    have := card_compl_add_card (oddSet G x)
    omega
  · intro T ht
    obtain ⟨B, hB, rfl⟩ := mem_image.mp ht
    rcases mem_union.mp hB with hold|hc
    · obtain ⟨hsub,hsize⟩ := old_size h hn hold
      rw [grow, ite_eq_left hsize]
      exact ⟨hsub.trans (subset_insert _ _), hsize⟩
    · obtain ⟨hsub,hsize⟩ := hnew B hc
      rw [grow, ite_eq_right (by omega), card_insert_of_notMem (fun hoB => hO (hsub hoB))]
      exact ⟨insert_subset_insert o hsub, hsize⟩
  · intro i hi j hj hij
    rcases mem_insert.mp hi with rfl|hip
    · exact hto j ((mem_insert.mp hj).resolve_left (Ne.symm hij))
    rcases mem_insert.mp hj with rfl|hjp
    · simpa only [and_comm] using hto i hip
    obtain ⟨T,⟨ht,hit,hjt⟩,hu⟩ := completed_unique h hn hip hjp hij
    refine ⟨grow k o T, ⟨mem_image_of_mem _ ht, (mem_grow (ho' _ hip)).mpr hit,
      (mem_grow (ho' _ hjp)).mpr hjt⟩, ?_⟩
    rintro B ⟨hb,hib,hjb⟩
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hb
    exact congrArg (grow k o) (hu C ⟨hc, (mem_grow (ho' _ hip)).mp hib,
      (mem_grow (ho' _ hjp)).mp hjb⟩)

/-- A graph of order 2(k²−1) at the upper endpoint forces an affine plane. -/
theorem of_penultimate {k : ℕ} (hk : 17 ≤ k)
    (h : 2 * (k ^ 2 - 1) ∈ attainable k (Real.sqrt k)) : AffineBlocks k := by
  classical
  obtain ⟨V,fv,G,dg,hc,hg,hs,he⟩ := h
  have hv := hc.nonempty
  let x := Classical.arbitrary V
  obtain ⟨o, ho⟩ := (G.degree_pos_iff_exists_adj x).mp (by rw [hg x]; omega)
  have hox : o ∈ oddSet G x := by
    have hl : 2*(k:ℝ)*((k:ℝ)-1) < Fintype.card V := by
      have hk2 : 1 < k ^ 2 := by nlinarith
      have ht : (Fintype.card V : ℝ) + 2 = 2*(k:ℝ)^2 := by
        exact_mod_cast (show Fintype.card V + 2 = 2 * k ^ 2 by omega)
      have hh : (17:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h : Setup G k (Real.sqrt k) :=
      ⟨hg, hs, hl, by omega, Real.sq_sqrt (by positivity), Real.sqrt_pos.mpr (by positivity)⟩
    exact (flip_side h (Or.inr hk) x ho.symm).mpr (twin_out (self_twin h x))
  exact ⟨V, fv, inferInstance, _, _, complete_penultimate G k hk hg hs he x o hox⟩

/-- A graph of order 2k² at the upper endpoint forces an affine plane. -/
theorem of_top {k : ℕ} (hk : 17 ≤ k)
    (h : 2 * k ^ 2 ∈ attainable k (Real.sqrt k)) : AffineBlocks k := by
  classical
  obtain ⟨V,fv,G,dg,hc,hg,hs,he⟩ := h
  have hv := hc.nonempty
  let x := Classical.arbitrary V
  obtain ⟨hcard, _, hplane⟩ := affine_completion G k (by omega) hg hs he x
  exact ⟨V, fv, inferInstance, _, _, hcard, hplane⟩

end MooreGeometry
