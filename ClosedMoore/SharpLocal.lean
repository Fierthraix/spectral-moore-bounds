module

public import SharpForm

/-!
# Spectral estimates on local configurations
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

def common (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :=
  G.neighborFinset i ∩ G.neighborFinset j

def R (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) : ℕ :=
  if i = j then 0 else (common G i j).card

def u (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℝ) (i : V) : V → ℝ :=
  G.adjMatrix ℝ *ᵥ Pi.single i 1 + s • Pi.single i 1

def density (d : ℕ) (V : Type) [Fintype V] : ℝ := d * ((d:ℝ)-1) / Fintype.card V

def cap (d : ℕ) (s : ℝ) (V : Type) [Fintype V] := density d V * (d+s)

def D (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (s : ℝ) (i j : V) :=
  pair (form G d s) (u G s i) (u G s j)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {s : ℝ}
variable (h : Setup G d s)


omit [Nonempty V] in
theorem rsymm (i j : V) : R G i j = R G j i := by
  by_cases e : i=j
  · rw [e]
  · simp [R,e,Ne.symm e,common,inter_comm]

omit [Nonempty V] in
theorem adj_common (i j : V) :
    (G.adjMatrix ℝ * G.adjMatrix ℝ) i j = (common G i j).card := by
  rw [Matrix.mul_apply]
  have e : common G i j = univ.filter (fun x => G.Adj i x ∧ G.Adj j x) := by
    ext
    simp [common,mem_neighborFinset]
  rw [e,← sum_boole]
  refine sum_congr rfl fun a _ => ?_
  have f : G.adjMatrix ℝ a j = G.adjMatrix ℝ j a := G.isSymm_adjMatrix.apply j a
  rw [f]
  by_cases x : G.Adj i a <;> by_cases y : G.Adj j a <;> simp [adjMatrix_apply,x,y]

omit [Nonempty V] in
theorem m_apply (z : V → ℝ) (i : V) :
    (form G d s *ᵥ z) i =
      s*z i - ∑ x ∈ G.neighborFinset i, z x +
        ((d-s) / Fintype.card V)*(∑ x, z x) := by
  rw [form,shift,sub_mulVec,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,ones_mul]
  simp [G.adjMatrix_mulVec_apply]
  ring

include h

theorem mu (i j : V) :
    (form G d s *ᵥ u G s j) i = density d V - R G i j := by
  let w : V → ℝ := Pi.single j 1
  have hsum : ∑ i, u G s j i = (d:ℝ)+s := by
    simp only [u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,
      reg_sum (reg_graph G h.reg),← mul_sum]
    simp
  have e : (form G d s *ᵥ u G s j) i =
      s^2*w i - (G.adjMatrix ℝ * G.adjMatrix ℝ) i j +
      ((d-s)/Fintype.card V)*((d:ℝ)+s) := by
    rw [form,shift,sub_mulVec,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,ones_mul,hsum]
    rw [u,mulVec_add, mulVec_smul, mulVec_mulVec]
    rw [mulVec_single_one]
    simp only [w,mulVec_single_one,col,transpose_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hf : ((d-s)/Fintype.card V)*((d:ℝ)+s) = density d V := by
    unfold density
    field_simp
    linarith [h.root]
  rw [e,hf,adj_common,h.root]
  by_cases hij : i=j
  · subst j
    simp [w,common,R,h.reg i]
  · simp [R,w,hij]
    ring

omit [Nonempty V] h in
theorem u_dot (i : V) (z : V → ℝ) :
    u G s i ⬝ᵥ z = (∑ a ∈ G.neighborFinset i, z a) + s * z i := by
  have hf : (G.adjMatrix ℝ).IsSymm := G.isSymm_adjMatrix
  rw [u,add_dotProduct,smul_dotProduct,single_dotProduct,dotProduct_comm,
    dotProduct_mulVec,← mulVec_transpose,hf,dotProduct_comm,single_dotProduct]
  simp [adjMatrix_mulVec_apply]

theorem D_eq (i j : V) :
    D G d s i j = cap d s V - (∑ a ∈ G.neighborFinset i, (R G a j:ℝ)) - s*R G i j := by
  rw [D,pair,u_dot]
  simp_rw [mu h]
  rw [sum_sub_distrib,sum_const,card_neighborFinset_eq_degree,h.reg i,nsmul_eq_mul,cap]
  ring

theorem dsymm (i j : V) : D G d s i j = D G d s j i := pair_symm h _ _

theorem dupper (i j : V) : D G d s i j ≤ cap d s V - s*R G i j := by
  rw [D_eq h]
  have : 0 ≤ ∑ a ∈ G.neighborFinset i, (R G a j:ℝ) := by positivity
  linarith

omit h [Nonempty V] in
theorem path_one {i j a : V} (e : i ≠ j) (p : G.Adj i a) (q : G.Adj a j) :
    1 ≤ R G i j := by
  rw [R,ite_eq_right e]
  apply card_pos.mpr
  exact ⟨a,by simp [common,mem_neighborFinset,p,q.symm]⟩

omit h [Nonempty V] in
theorem path_two {i j a b : V} (e : i ≠ j) (f : a ≠ b) (p : G.Adj i a) (q : G.Adj a j)
    (r : G.Adj i b) (t : G.Adj b j) :
    2 ≤ R G i j := by
  rw [R,ite_eq_right e]
  exact one_lt_card.mpr ⟨a,by simp [common,mem_neighborFinset,p,q.symm],
    b,by simp [common,mem_neighborFinset,r,t.symm],f⟩

omit [Nonempty V] in
theorem edge_sum {i j : V} (p : G.Adj i j) :
    (d:ℝ)-1 ≤ ∑ a ∈ G.neighborFinset i, (R G a j : ℝ) ∧
    (∀ b, G.Adj i b → 2 ≤ R G b j →
      (d:ℝ) ≤ ∑ a ∈ G.neighborFinset i, (R G a j : ℝ)) := by
  have b0 (a : V) (ha : a ∈ G.neighborFinset i) :
      (if a = j then 0 else 1) ≤ R G a j := by
    split
    · omega
    · exact path_one (by assumption) (show G.Adj i a by simpa using ha).symm p
  have he : ∑ a ∈ G.neighborFinset i, (if a = j then 0 else 1:ℕ) = d-1 := by
    rw [← sum_erase_add _ _ (by simpa using p : j ∈ G.neighborFinset i)]
    simp only [ite_true,add_zero]
    rw [sum_congr rfl (g := fun _ => (1:ℕ)) (fun a ha => ite_eq_right (mem_erase.mp ha).1),
      sum_const,card_erase_of_mem (by simpa using p),card_neighborFinset_eq_degree,h.reg i]
    simp
  have hd := h.degree
  constructor
  · have hle := sum_le_sum b0
    rw [he] at hle
    rw [sub_le_iff_le_add]
    exact_mod_cast Nat.sub_le_iff_le_add.mp hle
  · intro b hb he'
    have he'' := sum_lt_sum b0 ⟨b,by simpa using hb,by split <;> omega⟩
    rw [he] at he''
    exact_mod_cast (show d ≤ ∑ a ∈ G.neighborFinset i, R G a j by omega)

end
end SharpMoore
