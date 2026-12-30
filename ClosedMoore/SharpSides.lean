module

public import SharpBelow

/-!
# Bipartition and its sizes at large order
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {s : ℝ}
variable (h : Setup G d s)
include h


theorem self_twin (x : V) : x ∈ twins G x := by
  apply mem_compl.mpr
  intro hx
  rcases mem_union.mp hx with h1|h2
  · exact self_out x h1
  obtain ⟨a,ha,hax⟩ := mem_biUnion.mp h2
  rw [mem_shell,edge_zero h ((G.mem_neighborFinset a x).mp hax).symm] at ha
  contradiction

theorem side_free {x i j : V} (hi : i ∉ oddSet G x) (hj : j ∉ oddSet G x)
    (p : G.Adj i j) : False := by
  have ti : i ∈ twins G x := mem_compl.mpr (fun e => (mem_union.mp e).elim
    (fun f => hj (mem_biUnion.mpr ⟨i,f,(G.mem_neighborFinset i j).mpr p⟩)) hi)
  have tj : j ∈ twins G x := mem_compl.mpr (fun e => (mem_union.mp e).elim
    (fun f => hi (mem_biUnion.mpr ⟨j,f,(G.mem_neighborFinset j i).mpr p.symm⟩)) hj)
  exact twin_free h ti tj p

theorem even_count (x : V) : 2*(oddSet G x)ᶜ.card ≤ Fintype.card V := by
  let T := (oddSet G x)ᶜ
  let A := G.adjMatrix ℕ
  have hr (i : V) : ∑ j, A i j = d := by
    have h' := G.adjMatrix_mulVec_apply i (fun _ => (1:ℕ))
    simpa [A,mulVec,dotProduct,h.reg i] using h'
  have h1 (i : V) (hi : i ∈ T) : ∑ j ∈ Tᶜ, A i j = d := by
    have he : ∑ j ∈ T, A i j = 0 := by
      refine sum_eq_zero fun j hj => ?_
      exact ite_eq_right (side_free h (mem_compl.mp hi) (mem_compl.mp hj))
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

variable (hn : 2*d^2 ≤ Fintype.card V ∨ 17 ≤ d)
include hn

theorem side_size (x : V) : 2*(oddSet G x).card = Fintype.card V := by
  have := odd_count h hn x
  have := even_count h x
  have := card_compl_add_card (oddSet G x)
  omega

theorem flip_side {i j : V} (x : V) (p : G.Adj i j) :
    i ∈ oddSet G x ↔ j ∉ oddSet G x := by
  exact ⟨fun hi hj => odd_free h hn hi hj p, fun hj => by
    by_contra hi
    exact side_free h hi hj p⟩

theorem flip_three {i j : V} (x : V) (e : j ∈ oddSet G i) :
    i ∈ oddSet G x ↔ j ∉ oddSet G x := by
  obtain ⟨a,b,p,q,r⟩ := odd_path e
  rw [flip_side h hn x p,flip_side h hn x q,not_not,flip_side h hn x r]

theorem shell_even {x i : V} (hi : i ∈ shell G x) : i ∉ oddSet G x := by
  obtain ⟨a,p,q⟩ := shell_path hi
  rw [← flip_side h hn x q]
  exact (flip_side h hn x p.symm).mpr (fun e =>
    mem_compl.mp (self_twin h x) (mem_union_right _ e))

theorem layers (x : V) :
    (twins G x).card + (shell G x).card + (oddSet G x).card = Fintype.card V := by
  have he : Disjoint (shell G x) (oddSet G x) :=
    disjoint_left.mpr (fun _ hi => shell_even h hn hi)
  rw [add_assoc,← card_union_of_disjoint he]
  exact card_compl_add_card _

end
end SharpMoore
