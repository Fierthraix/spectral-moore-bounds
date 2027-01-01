module

public import CellDefs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Semiregularity on twin classes

Two class-preserving automorphisms agreeing at one vertex agree along every walk.
The orbit partitions of all subgroups of this kernel consequently have constant
cell size. The inverse permutation exchanges the two directions of each matching.
-/

@[expose] public section
noncomputable section

namespace MooreDensity

open SharpMoore SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {s : ℝ}

/-- The kernel of the action on twin classes, viewed as permutations of vertices. -/
def classKernel (h : Setup G k s) : Subgroup (Equiv.Perm V) where
  carrier := {g | (∀ i, g i ∈ twins G i) ∧ ∀ i j, G.Adj (g i) (g j) ↔ G.Adj i j}
  one_mem' := ⟨self_twin h, fun _ _ => Iff.rfl⟩
  mul_mem' := by
    rintro f g ⟨hf, df⟩ ⟨hg, dg⟩
    refine ⟨fun i => ?_, fun i j => (df (g i) (g j)).trans (dg i j)⟩
    rw [← twin_same h (hg i)]
    exact hf (g i)
  inv_mem' := by
    rintro f ⟨hf, df⟩
    constructor
    · intro i
      apply (twin_iff h).mpr
      have e := twin_same h (hf (f.symm i))
      rw [Equiv.apply_symm_apply] at e
      exact e.symm
    · intro i j
      change G.Adj (f.symm i) (f.symm j) ↔ _
      simpa only [Equiv.apply_symm_apply] using (df (f.symm i) (f.symm j)).symm

variable (h : Setup G k s) (hc : G.Connected)

include h in
theorem twin_neighbor {x i j v : V}
    (hi : i ∈ twins G x) (hj : j ∈ twins G x)
    (ei : G.Adj i v) (ej : G.Adj j v) : i = j := by
  by_contra ne
  have he := path_one ne ei ej.symm
  rw [← twin_R h hi hj i] at he
  simp [R] at he

include hc in
theorem class_eval_injective (i : V) :
    Function.Injective (fun g : classKernel h => g.val i) := by
  intro f g e
  apply Subtype.ext
  apply Equiv.ext
  intro j
  obtain ⟨w⟩ := hc j i
  induction w with
  | nil => exact e
  | @cons u v w huv _ ih =>
    have ef := (f.property.2 u v).mpr huv
    have eg := (g.property.2 u v).mpr huv
    specialize ih e
    change f.val v = g.val v at ih
    rw [ih] at ef
    exact twin_neighbor h (f.property.1 u) (g.property.1 u) ef eg

/-- The common cell size divides every twin-class size. -/
theorem CompatibleCells.dvd_card {r : ℕ} (D : CompatibleCells G r)
    (h : Setup G k s) (i : V) : r ∣ (twins G i).card := by
  let S := (twins G i).image D.cell
  have cover : S.biUnion id = twins G i := by
    ext x
    constructor
    · intro hx
      obtain ⟨A, hA, hm⟩ := mem_biUnion.mp hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hA
      rw [← twin_same h hy]
      exact D.sub y hm
    · intro hx
      exact mem_biUnion.mpr ⟨D.cell x, mem_image_of_mem D.cell hx, D.self x⟩
  have dis : (↑S : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB ne
    obtain ⟨x, _, rfl⟩ := mem_image.mp hA
    obtain ⟨y, _, rfl⟩ := mem_image.mp hB
    exact disjoint_left.mpr fun z hz hz' => ne ((D.same x z hz).symm.trans (D.same y z hz'))
  rw [← cover, card_biUnion dis]
  apply Finset.dvd_sum
  intro A hA
  obtain ⟨x, _, rfl⟩ := mem_image.mp hA
  exact dvd_of_eq (D.size x).symm

/-- Each subgroup gives compatible cells, with one vertex per group element. -/
def subgroupCells (h : Setup G k s) (hc : G.Connected)
    (S : Subgroup (classKernel h)) [Fintype S] : CompatibleCells G (Fintype.card S) := by
  let ev (i : V) (g : S) := g.val.val i
  let C (i : V) := univ.image (ev i)
  have sub (i : V) : C i ⊆ twins G i := by
    intro j hj
    obtain ⟨g, _, rfl⟩ := mem_image.mp hj
    exact g.val.property.1 i
  have le (i j : V) : (C i ∩ G.neighborFinset j).card ≤ (C j ∩ G.neighborFinset i).card := by
    by_cases he : (C i ∩ G.neighborFinset j).Nonempty
    · obtain ⟨x, hx⟩ := he
      obtain ⟨hx', hjx⟩ := mem_inter.mp hx
      obtain ⟨g, _, rfl⟩ := mem_image.mp hx'
      apply le_trans (b := 1)
      · apply card_le_one.mpr
        intro a ha b hb
        obtain ⟨ha', hja⟩ := mem_inter.mp ha
        obtain ⟨hb', hjb⟩ := mem_inter.mp hb
        exact twin_neighbor h (sub i ha') (sub i hb')
          ((G.mem_neighborFinset j a).mp hja).symm ((G.mem_neighborFinset j b).mp hjb).symm
      · apply card_pos.mpr
        refine ⟨ev j g⁻¹, mem_inter.mpr ⟨mem_image_of_mem (ev j) (mem_univ _), ?_⟩⟩
        apply (G.mem_neighborFinset i _).mpr
        apply (g.val.property.2 i _).mp
        change G.Adj (ev i g) (g.val.val (g.val.val.symm j))
        rw [Equiv.apply_symm_apply]
        exact ((G.mem_neighborFinset j _).mp hjx).symm
    · rw [not_nonempty_iff_eq_empty.mp he, card_empty]
      exact Nat.zero_le _
  refine ⟨C, fun i => mem_image.mpr ⟨1, mem_univ _, rfl⟩, ?_, sub, ?_,
    fun i j => le_antisymm (le i j) (le j i)⟩
  · intro i j hj
    obtain ⟨g, _, rfl⟩ := mem_image.mp hj
    ext x
    constructor
    · intro hx
      obtain ⟨f, _, rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨f * g, mem_univ _, rfl⟩
    · intro hx
      obtain ⟨f, _, rfl⟩ := mem_image.mp hx
      refine mem_image.mpr ⟨f * g⁻¹, mem_univ _, ?_⟩
      change f.val.val (g.val.val.symm (g.val.val i)) = f.val.val i
      rw [Equiv.symm_apply_apply]
  · intro i
    have inj : Function.Injective (ev i) := by
      intro f g e
      exact Subtype.ext (class_eval_injective h hc i e)
    exact (card_image_of_injective univ inj).trans card_univ

/-- A nonidentity class-preserving graph automorphism forces compatible cells
of prime size. The prime-order element is obtained inside the class kernel. -/
theorem orbit_cells (h : Setup G k s) (hc : G.Connected)
    (g : G ≃g G) (hg : ∀ i, g i ∈ twins G i) (hne : ∃ i, g i ≠ i) :
    ∃ p : ℕ, p.Prime ∧ Nonempty (CompatibleCells G p) := by
  classical
  let f : classKernel h := ⟨g.toEquiv, hg, fun _ _ => g.map_rel_iff⟩
  have hf : f ≠ 1 := by
    obtain ⟨i, hi⟩ := hne
    intro e
    exact hi (congrArg (fun a : classKernel h => a.val i) e)
  let : Fintype (classKernel h) := Fintype.ofFinite _
  let : Nontrivial (classKernel h) := ⟨f, 1, hf⟩
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (Fintype.one_lt_card (α := classKernel h)).ne'
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card p hd
  refine ⟨p, hp, ?_⟩
  rw [← ha, ← Fintype.card_zpowers]
  exact ⟨subgroupCells h hc (Subgroup.zpowers a)⟩

end MooreDensity
end
