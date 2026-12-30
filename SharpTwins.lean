module

public import SharpSeven

/-!
# Equality of common-neighbor columns outside the first three layers
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

def oddSet (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (shell G x).biUnion (fun i => G.neighborFinset i)

def twins (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (shell G x ∪ oddSet G x)ᶜ

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {s : ℝ}
variable (h : Setup G d s)
include h

variable (hn : 2*d^2 ≤ Fintype.card V ∨ 17 ≤ d)
include hn

omit h hn [Nonempty V] in
theorem odd_path {x j : V} (e : j ∈ oddSet G x) :
    ∃ a b, G.Adj x a ∧ G.Adj a b ∧ G.Adj b j := by
  obtain ⟨b,hb,hj⟩ := mem_biUnion.mp e
  obtain ⟨a,p,q⟩ := shell_path hb
  exact ⟨a,b,p,q,by simpa using hj⟩

theorem odd_free {x i j : V} (e : i ∈ oddSet G x) (f : j ∈ oddSet G x)
    (p : G.Adj i j) : False := by
  obtain ⟨a,b,g,h₁,h₂⟩ := odd_path e
  obtain ⟨c,d,t,t₁,t₂⟩ := odd_path f
  exact seven h hn g h₁ h₂ p t₂.symm t₁.symm t.symm

omit hn in
theorem twin_eq {x i : V} (e : i ∈ twins G x) :
    form G d s *ᵥ u G s i = form G d s *ᵥ u G s x := by
  obtain ⟨f,g⟩ := not_or.mp (mt mem_union.mpr (mem_compl.mp e))
  have hi : R G i x = 0 := by
    rw [rsymm]
    rw [mem_shell] at f
    have := no_square h x i
    omega
  have hz : ∑ a ∈ G.neighborFinset i, (R G a x : ℝ) = 0 := by
    apply sum_eq_zero
    intro a ha
    have ha' : a ∉ shell G x := fun w => g (mem_biUnion.mpr
      ⟨a,w,(G.mem_neighborFinset a i).mpr ((G.mem_neighborFinset i a).mp ha).symm⟩)
    rw [mem_shell] at ha'
    rw [rsymm,show R G x a = 0 by have := no_square h x a; omega]
    simp
  have hd : D G d s i x = cap d s V := by rw [D_eq h,hz,hi]; simp
  rw [← sub_eq_zero,← mulVec_sub]
  apply null h
  have hh : ∀ a b c : V → ℝ, pair (form G d s) (a-b) c =
      pair (form G d s) a c - pair (form G d s) b c := by simp [pair,sub_dotProduct]
  have hr : ∀ a b c : V → ℝ, pair (form G d s) a (b-c) =
      pair (form G d s) a b - pair (form G d s) a c :=
    by simp [pair,mulVec_sub,dotProduct_sub]
  simp only [hh,hr,← D.eq_def,diag_eq h,dsymm h x i,hd,sub_self]

omit hn in
theorem twin_R {x i j : V} (e : i ∈ twins G x) (f : j ∈ twins G x) (a : V) :
    R G a i = R G a j := by
  have hh := congrFun ((twin_eq h e).trans (twin_eq h f).symm) a
  rw [mu h,mu h] at hh
  exact_mod_cast sub_right_inj.mp hh

omit hn in
theorem twin_free {x i j : V} (e : i ∈ twins G x) (f : j ∈ twins G x)
    (p : G.Adj i j) : False := by
  have hd : D G d s i j = D G d s i i := by
    rw [D,D,pair,pair,twin_eq h f,twin_eq h e]
  rw [diag_eq h,D_eq h,edge_zero h p] at hd
  have hs := (edge_sum h p).1
  have hk : (9:ℝ) ≤ d := by exact_mod_cast h.degree
  push_cast at hd
  linarith

omit hn in
theorem twin_count (x : V) :
    (twins G x).card*d ≤ (oddSet G x).card := by
  let N := fun j => G.neighborFinset j
  have hdis : (↑(twins G x) : Set V).PairwiseDisjoint N := by
    intro i hi j hj hij
    rw [Function.onFun,Finset.disjoint_left]
    intro a hai haj
    have hm := path_one hij ((G.mem_neighborFinset i a).mp hai)
      ((G.mem_neighborFinset j a).mp haj).symm
    rw [← twin_R h hi hj i] at hm
    simp [R] at hm
  have hb : (twins G x).biUnion N ⊆ oddSet G x := by
    intro a ha
    obtain ⟨j,hj,hja⟩ := mem_biUnion.mp ha
    by_contra hn'
    have hax : a ∉ shell G x := fun w => mem_compl.mp hj (mem_union_right _
      (mem_biUnion.mpr ⟨a,w,(G.mem_neighborFinset a j).mpr
        ((G.mem_neighborFinset j a).mp hja).symm⟩))
    have hat : a ∈ twins G x := mem_compl.mpr (by simp [hax,hn'])
    exact twin_free h hj hat ((G.mem_neighborFinset j a).mp hja)
  have he := card_le_card hb
  rw [card_biUnion hdis] at he
  simpa [N,show ∀ u, G.degree u = d from h.reg] using he

theorem odd_count (x : V) : 2*(oddSet G x).card ≤ Fintype.card V := by
  let T := oddSet G x
  let A := G.adjMatrix ℕ
  have hr (i : V) : ∑ j, A i j = d := by
    have h' := G.adjMatrix_mulVec_apply i (fun _ => (1:ℕ))
    simpa [A,mulVec,dotProduct,h.reg i] using h'
  have h1 (i : V) (hi : i ∈ T) : ∑ j ∈ Tᶜ, A i j = d := by
    have he : ∑ j ∈ T, A i j = 0 := by
      refine sum_eq_zero fun j hj => ?_
      exact ite_eq_right (odd_free h hn hi hj)
    have ha := sum_add_sum_compl T (fun j => A i j)
    rw [he,zero_add,hr] at ha
    exact ha
  have hb : T.card * d ≤ Tᶜ.card * d := by
    calc
      _ = ∑ i ∈ T, ∑ j ∈ Tᶜ, A i j := by
        rw [sum_congr rfl (g := fun _ => d) h1,sum_const,smul_eq_mul]
      _ = ∑ j ∈ Tᶜ, ∑ i ∈ T, A i j := sum_comm
      _ ≤ ∑ _j ∈ Tᶜ, d := by
        refine sum_le_sum fun j _ => ?_
        have hs (i : V) : A i j = A j i := G.isSymm_adjMatrix.apply j i
        simp_rw [hs]
        rw [← hr j]
        exact sum_le_sum_of_subset (subset_univ _)
      _ = _ := by simp
  have hd := h.degree
  have hc := Nat.le_of_mul_le_mul_right hb (by omega)
  change 2*T.card ≤ _
  have := card_compl_add_card T
  omega

end
end SharpMoore
