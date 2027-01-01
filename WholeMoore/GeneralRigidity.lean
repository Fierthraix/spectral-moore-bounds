module

public import GeneralSplit
public import Mathlib.Combinatorics.Configuration

/-!
# Rigidity at the projective-plane order

For degree d ≥ 17 and second eigenvalue at most √d, equality in the
projective-plane order forces all classes to have size one. The resulting
incidence relation gives a projective plane of order d-1 on the two vertex
subtypes. This makes no uniqueness or coordinatization claim.
-/

@[expose] public section
namespace SharpMoore.General
noncomputable section
open Finset SimpleGraph MooreGap

variable {V : Type} [Fintype V] [DecidableEq V]
variable {d : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℝ} {P L : Finset V}

/-- The two parts of an incidence graph, with joins and meets stated in the original graph. -/
structure ProjectiveDesign (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (P L : Finset V) : Prop where
  large : 17 ≤ d
  point_count : P.card = d*(d-1)+1
  line_count : L.card = d*(d-1)+1
  separated : Disjoint P L
  cover : P ∪ L = univ
  degree : ∀ i, G.degree i = d
  across : ∀ i j, G.Adj i j → ((i ∈ P ∧ j ∈ L) ∨ (i ∈ L ∧ j ∈ P))
  join : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → ∃! k, k ∈ L ∧ G.Adj i k ∧ G.Adj j k
  meet : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → ∃! k, k ∈ P ∧ G.Adj i k ∧ G.Adj j k

section Equality
variable [Nonempty V]

theorem half_join (h : Setup G d s) (hd : 17 ≤ d) (hn : Fintype.card V = 2*(d*(d-1)+1))
    (hp : Half G P) {i j : V} (hi : i ∈ P) (hj : j ∈ P) (e : i ≠ j) :
    ∃! k, k ∈ Pᶜ ∧ G.Adj i k ∧ G.Adj j k := by
  obtain ⟨z,_,_,_,hz,ht⟩ := defect h (Or.inr hd) i
  have hc : (twins G i).card ≤ 1 := by have := ht i; omega
  have hne : j ∉ twins G i := fun hji => e (card_le_one.mp hc i (self_twin h i) j hji)
  have hs : j ∉ oddSet G i := mem_compl.mp (by rw [opposite_side h (Or.inr hd) hp hi]; exact hj)
  have hu := common_or_class h e hs
  rw [ite_eq_right hne] at hu
  obtain ⟨k,hk⟩ := card_eq_one.mp hu
  have he (a : V) : (G.Adj i a ∧ G.Adj j a) ↔ a = k := by
    have he' : a ∈ common G i j ↔ a = k := by rw [hk,mem_singleton]
    simpa [common] using he'
  have ha := (he k).mpr rfl
  exact ⟨k,⟨opposite_adj h (Or.inr hd) hp hi ha.1,ha⟩,fun a ha' => (he a).mp ha'.2⟩

/-- Any vertex can serve as the root that chooses the two sides. -/
theorem projective_design (h : Setup G d s) (hd : 17 ≤ d) (hn : Fintype.card V = 2*(d*(d-1)+1)) (x : V) :
    ProjectiveDesign G d (oddSet G x)ᶜ (oddSet G x) := by
  obtain ⟨hl,hp⟩ := both_halves h (Or.inr hd) x
  refine ⟨hd,by have := hp.size; omega, by have := hl.size; omega,
    disjoint_compl_left, by ext; simp, h.reg, ?_, ?_, ?_⟩
  · intro i j e
    by_cases hi : i ∈ oddSet G x
    · exact Or.inr ⟨hi,opposite_adj h (Or.inr hd) hl hi e⟩
    · have hi' := mem_compl.mpr hi
      exact Or.inl ⟨hi',by simpa only [compl_compl] using opposite_adj h (Or.inr hd) hp hi' e⟩
  · intro i hi j hj e
    simpa only [compl_compl] using half_join h hd hn hp hi hj e
  · exact fun _ hi _ hj e => half_join h hd hn hl hi hj e

end Equality

/-- Rigidity directly under a spectral upper bound at most √d. -/
theorem extremizer (G : SimpleGraph V) [DecidableRel G.Adj] {b : ℝ}
    (hd : 17 ≤ d) (hb : b ≤ Real.sqrt d) (hg : G.IsRegularOfDegree d)
    (hs : SecondAtMost (G.adjMatrix ℝ) b) (hn : Fintype.card V = 2*(d*(d-1)+1)) :
    ∃ P L, ProjectiveDesign G d P L := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have he : 2*(d:ℝ)*((d:ℝ)-1) < Fintype.card V := by
    rw [mul_assoc,← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ d)]
    exact_mod_cast (show 2*(d*(d-1)) < Fintype.card V by omega)
  have hp : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
  have h : Setup G d (Real.sqrt d) :=
    ⟨hg,(fun v t hv hz hx => (hs v t hv hz hx).trans hb),he,by omega,Real.sq_sqrt (by positivity),hp⟩
  exact ⟨_,_,projective_design h hd hn (Classical.arbitrary V)⟩

namespace ProjectiveDesign

/-- Membership in the plane means adjacency in the original graph. -/
@[instance_reducible]
def incidence (G : SimpleGraph V) (P L : Finset V) : Membership ↥P ↥L :=
  ⟨fun l p => G.Adj p.val l.val⟩

variable (D : ProjectiveDesign G d P L)
include D

/-- Two neighbourhoods cover at most twice the degree. -/
theorem outside {S : Finset V} (hs : S.card = d*(d-1)+1) (i j : V) :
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
  have hl : 3 ≤ d-1 := by have := D.large; omega
  nlinarith [Nat.mul_le_mul_left d hl]

/-- A nondegenerate configuration of three points and three lines. -/
theorem triangle :
    letI := incidence G P L
    ∃ (p₁ p₂ p₃ : ↥P) (l₁ l₂ l₃ : ↥L),
      p₁ ∉ l₂ ∧ p₁ ∉ l₃ ∧ p₂ ∉ l₁ ∧ p₂ ∈ l₂ ∧ p₂ ∈ l₃ ∧ p₃ ∉ l₁ ∧ p₃ ∈ l₂ ∧ p₃ ∉ l₃ := by
  have hd := D.large
  have ht : 0 < d*(d-1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨b,hb,c,hc,hbc⟩ := one_lt_card.mp (show 1 < L.card by rw [D.line_count]; omega)
  obtain ⟨y,⟨hy,hby,hcy⟩,hu⟩ := D.meet b hb c hc hbc
  obtain ⟨x,hx,hxb,hxc⟩ := D.outside D.point_count b c
  have hn : 1 < (G.neighborFinset b).card := by
    rw [card_neighborFinset_eq_degree,D.degree]; omega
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
def plane (D : ProjectiveDesign G d P L) :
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
    Configuration.ProjectivePlane.order ↥P ↥L = d-1 := by
  let := incidence G P L
  let := D.plane
  have h := Configuration.ProjectivePlane.card_points ↥P ↥L
  rw [Fintype.card_coe,D.point_count] at h
  change Configuration.ProjectivePlane.order ↥P ↥L = d-1
  have hd : d-1+1 = d := Nat.sub_add_cancel (by have := D.large; omega)
  have hh := congrArg (· * (d-1)) hd
  rcases lt_trichotomy (Configuration.ProjectivePlane.order ↥P ↥L) (d-1) with hlt|he|hgt
  · nlinarith
  · exact he
  · nlinarith

end ProjectiveDesign

/-- All equality cases are incidence graphs of projective planes of order d-1.
The incidence relation is exactly adjacency on the two vertex subtypes. -/
theorem extremizer_plane (G : SimpleGraph V) [DecidableRel G.Adj] {b : ℝ}
    (hd : 17 ≤ d) (hb : b ≤ Real.sqrt d) (hg : G.IsRegularOfDegree d)
    (hs : SecondAtMost (G.adjMatrix ℝ) b) (hn : Fintype.card V = 2*(d*(d-1)+1)) :
    ∃ (P L : Finset V) (D : ProjectiveDesign G d P L),
      letI := ProjectiveDesign.incidence G P L
      letI := D.plane
      Configuration.ProjectivePlane.order ↥P ↥L = d-1 := by
  obtain ⟨P,L,D⟩ := extremizer G hd hb hg hs hn
  exact ⟨P,L,D,D.plane_order⟩

end
end SharpMoore.General
