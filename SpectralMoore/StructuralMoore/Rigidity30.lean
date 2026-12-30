module

public import Thirty
public import Mathlib.Combinatorics.Configuration

/-!
# Equality in the degree-thirty bound

At 1742 vertices the classes on each side have size one. Thus each pair
on either side has a unique common neighbour on the other side. Interpreting
adjacency as incidence gives a projective plane of order 29. No uniqueness
or coordinatization of the resulting plane is asserted.
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Finset SimpleGraph MooreGap

variable {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℝ} {P L : Finset V}

/-- The two parts of an incidence graph, with joins and meets stated in the original graph. -/
structure ProjectiveDesign29 (G : SimpleGraph V) [DecidableRel G.Adj] (P L : Finset V) : Prop where
  point_count : P.card = 871
  line_count : L.card = 871
  separated : Disjoint P L
  cover : P ∪ L = univ
  degree : ∀ i, G.degree i = 30
  across : ∀ i j, G.Adj i j → ((i ∈ P ∧ j ∈ L) ∨ (i ∈ L ∧ j ∈ P))
  join : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ∃! k, k ∈ L ∧ G.Adj i k ∧ G.Adj j k
  meet : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → ∃! k, k ∈ P ∧ G.Adj i k ∧ G.Adj j k

section Equality
variable [Nonempty V]

theorem half_join (h : Setup G 30 s) (hn : Fintype.card V = 1742)
    (hp : Half G P) {i j : V} (hi : i ∈ P) (hj : j ∈ P) (e : i ≠ j) :
    ∃! k, k ∈ Pᶜ ∧ G.Adj i k ∧ G.Adj j k := by
  obtain ⟨z,_,_,_,hz,ht⟩ := defect h (Or.inr (by decide)) i
  change Fintype.card V = 2*(870+z) at hz
  have hc : (twins G i).card ≤ 1 := by have := ht i; omega
  have hne : j ∉ twins G i := fun hji => e (card_le_one.mp hc i (self_twin h i) j hji)
  have hs : j ∉ oddSet G i := mem_compl.mp (by rw [opposite_side h hp hi]; exact hj)
  have hu := common_or_class h e hs
  rw [ite_eq_right hne] at hu
  obtain ⟨k,hk⟩ := card_eq_one.mp hu
  have he (a : V) : (G.Adj i a ∧ G.Adj j a) ↔ a = k := by
    have he' : a ∈ common G i j ↔ a = k := by rw [hk,mem_singleton]
    simpa [common] using he'
  have ha := (he k).mpr rfl
  exact ⟨k,⟨opposite_adj h hp hi ha.1,ha⟩,fun a ha' => (he a).mp ha'.2⟩

/-- Any vertex can serve as the root that chooses the two sides. -/
theorem projective_design_thirty (h : Setup G 30 s) (hn : Fintype.card V = 1742) (x : V) :
    ProjectiveDesign29 G (oddSet G x)ᶜ (oddSet G x) := by
  obtain ⟨hl,hp⟩ := both_halves h x
  refine ⟨by have := hp.size; omega, by have := hl.size; omega,
    disjoint_compl_left, by ext; simp, h.reg, ?_, ?_, ?_⟩
  · intro i j e
    by_cases hi : i ∈ oddSet G x
    · exact Or.inr ⟨hi,opposite_adj h hl hi e⟩
    · have hi' := mem_compl.mpr hi
      exact Or.inl ⟨hi',by simpa only [compl_compl] using opposite_adj h hp hi' e⟩
  · intro i hi j hj e
    simpa only [compl_compl] using half_join h hn hp hi hj e
  · exact fun _ hi _ hj e => half_join h hn hl hi hj e

end Equality

/-- Rigidity directly under a spectral upper bound at most √30. -/
theorem extremizer_thirty (G : SimpleGraph V) [DecidableRel G.Adj] {b : ℝ}
    (hb : b ≤ Real.sqrt 30) (hg : G.IsRegularOfDegree 30)
    (hs : SecondAtMost (G.adjMatrix ℝ) b) (hn : Fintype.card V = 1742) :
    ∃ P L, ProjectiveDesign29 G P L := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h : Setup G 30 (Real.sqrt 30) := by
    refine ⟨hg,(fun v t hv hz he => (hs v t hv hz he).trans hb),?_,by decide,?_,by positivity⟩
    · rw [hn]; norm_num
    · norm_num
  exact ⟨_,_,projective_design_thirty h hn (Classical.arbitrary V)⟩

namespace ProjectiveDesign29

/-- Membership in the plane means adjacency in the original graph. -/
@[instance_reducible]
def incidence (G : SimpleGraph V) (P L : Finset V) : Membership ↥P ↥L :=
  ⟨fun l p => G.Adj p.val l.val⟩

variable (D : ProjectiveDesign29 G P L)
include D

/-- Two neighbourhoods cover at most 60 vertices. -/
theorem outside {S : Finset V} (hs : S.card = 871) (i j : V) :
    ∃ x ∈ S, ¬G.Adj x i ∧ ¬G.Adj x j := by
  by_contra! h
  have hsub : S ⊆ G.neighborFinset i ∪ G.neighborFinset j := by
    intro x hx
    rw [mem_union,mem_neighborFinset,mem_neighborFinset]
    by_cases hi : G.Adj x i
    · exact Or.inl hi.symm
    · exact Or.inr (h x hx hi).symm
  have hle := (card_le_card hsub).trans (card_union_le _ _)
  rw [hs,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,D.degree,D.degree] at hle
  omega

/-- A nondegenerate configuration of three points and three lines. -/
theorem triangle :
    letI := incidence G P L
    ∃ (p₁ p₂ p₃ : ↥P) (l₁ l₂ l₃ : ↥L),
      p₁ ∉ l₂ ∧ p₁ ∉ l₃ ∧ p₂ ∉ l₁ ∧ p₂ ∈ l₂ ∧ p₂ ∈ l₃ ∧ p₃ ∉ l₁ ∧ p₃ ∈ l₂ ∧ p₃ ∉ l₃ := by
  obtain ⟨b,hb,c,hc,hbc⟩ := one_lt_card.mp (show 1 < L.card by rw [D.line_count]; decide)
  obtain ⟨y,⟨hy,hby,hcy⟩,hu⟩ := D.meet b hb c hc hbc
  obtain ⟨x,hx,hxb,hxc⟩ := D.outside D.point_count b c
  have hn : 1 < (G.neighborFinset b).card := by
    rw [card_neighborFinset_eq_degree,D.degree]; decide
  obtain ⟨z,hbz,hzy⟩ : ∃ z, G.Adj b z ∧ z ≠ y := by
    obtain ⟨k,hk,l,hl,hkl⟩ := one_lt_card.mp hn
    by_cases e : k = y
    · exact ⟨l,by simpa using hl,e ▸ hkl.symm⟩
    · exact ⟨k,by simpa using hk,e⟩
  have hz : z ∈ P := ((D.across b z hbz).resolve_left
    (fun h => disjoint_left.mp D.separated h.1 hb)).2
  have hzc : ¬G.Adj z c := fun e => hzy (hu z ⟨hz,hbz,e.symm⟩)
  obtain ⟨a,ha,hay,haz⟩ := D.outside D.line_count y z
  exact ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,
    hxb,hxc,(fun e => hay (Adj.symm e)),hby.symm,hcy.symm,(fun e => haz (Adj.symm e)),hbz.symm,hzc⟩

/-- A projective plane structure on the actual vertex subtypes. -/
@[instance_reducible]
def plane (D : ProjectiveDesign29 G P L) :
    letI := incidence G P L
    Configuration.ProjectivePlane ↥P ↥L := by
  letI := incidence G P L
  have pts {a b : ↥L} (e : a ≠ b) : ∃ p : ↥P, p ∈ a ∧ p ∈ b := by
    obtain ⟨x,⟨hx,hax,hbx⟩,_⟩ := D.meet _ a.property _ b.property (mt Subtype.ext e)
    exact ⟨⟨x,hx⟩,hax.symm,hbx.symm⟩
  have lns {x y : ↥P} (e : x ≠ y) : ∃ l : ↥L, x ∈ l ∧ y ∈ l := by
    obtain ⟨a,⟨ha,hxa,hya⟩,_⟩ := D.join _ x.property _ y.property (mt Subtype.ext e)
    exact ⟨⟨a,ha⟩,hxa,hya⟩
  refine {
    exists_point := ?_
    exists_line := ?_
    eq_or_eq := ?_
    mkPoint := fun e => (pts e).choose
    mkPoint_ax := fun e => (pts e).choose_spec
    mkLine := fun e => (lns e).choose
    mkLine_ax := fun e => (lns e).choose_spec
    exists_config := D.triangle
  }
  · intro a
    obtain ⟨x,hx,hxa,_⟩ := D.outside D.point_count a.val a.val
    exact ⟨⟨x,hx⟩,hxa⟩
  · intro x
    obtain ⟨a,ha,hax,_⟩ := D.outside D.line_count x.val x.val
    exact ⟨⟨a,ha⟩,fun e => hax (Adj.symm e)⟩
  · intro x y a b hxa hya hxb hyb
    refine or_iff_not_imp_left.mpr fun e => Subtype.ext ?_
    exact (D.join _ x.property _ y.property (mt Subtype.ext e)).unique
      ⟨a.property,hxa,hya⟩ ⟨b.property,hxb,hyb⟩

/-- The parameter is forced by the number of points. -/
theorem plane_order :
    letI := incidence G P L
    letI := D.plane
    Configuration.ProjectivePlane.order ↥P ↥L = 29 := by
  let := incidence G P L
  let := D.plane
  have h := Configuration.ProjectivePlane.card_points ↥P ↥L
  rw [Fintype.card_coe,D.point_count] at h
  change Configuration.ProjectivePlane.order ↥P ↥L = 29
  rcases lt_trichotomy (Configuration.ProjectivePlane.order ↥P ↥L) 29 with hlt|he|hgt
  · nlinarith
  · exact he
  · nlinarith

end ProjectiveDesign29

/-- All equality cases are incidence graphs of order-29 projective planes.
The incidence relation is exactly adjacency on the two vertex subtypes. -/
theorem extremizer_plane_thirty (G : SimpleGraph V) [DecidableRel G.Adj] {b : ℝ}
    (hb : b ≤ Real.sqrt 30) (hg : G.IsRegularOfDegree 30)
    (hs : SecondAtMost (G.adjMatrix ℝ) b) (hn : Fintype.card V = 1742) :
    ∃ (P L : Finset V) (D : ProjectiveDesign29 G P L),
      letI := ProjectiveDesign29.incidence G P L
      letI := D.plane
      Configuration.ProjectivePlane.order ↥P ↥L = 29 := by
  obtain ⟨P,L,D⟩ := extremizer_thirty G hb hg hs hn
  exact ⟨P,L,D,D.plane_order⟩

end
end SharpMoore
