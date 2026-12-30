module

public import MooreScalar
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Integral defect matrix for a regular simple graph
-/

@[expose] public section
namespace MooreGap
noncomputable section
open Matrix Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

def J (V : Type) : Matrix V V ℝ := Matrix.of (fun _ _ => 1)

def defect (A : Matrix V V ℝ) (k : ℝ) := A * A + A - (k-1) • (1 : Matrix V V ℝ) - J V

def shift (A : Matrix V V ℝ) (k l : ℝ) :=
  A - ((k-l) / Fintype.card V) • J V

def Regular (A : Matrix V V ℝ) (k : ℝ) :=
  A.IsSymm ∧ ∀ i, ∑ j, A i j = k

variable {A : Matrix V V ℝ} {k l : ℝ}

omit [DecidableEq V] in
theorem reg_const (h : Regular A k) (z : ℝ) :
    A *ᵥ (fun _ => z) = fun _ => k*z := by
  funext i
  simp [mulVec,dotProduct,← sum_mul,h.2]

omit [DecidableEq V] in
theorem reg_sum (h : Regular A k) (x : V → ℝ) :
    ∑ i, (A *ᵥ x) i = k * ∑ i, x i := by
  simp only [mulVec,dotProduct]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [← sum_mul]
  congr 1
  exact (sum_congr rfl fun j _ => h.1.apply i j).trans (h.2 i)

omit [DecidableEq V] in
theorem ones_mul (x : V → ℝ) :
    (J V) *ᵥ x = fun _ => ∑ i, x i := by
  funext i
  simp [mulVec,dotProduct,J]

omit [DecidableEq V] in
theorem shift_symm (h : Regular A k) (l : ℝ) :
    (shift A k l).IsHermitian := by
  rw [isHermitian_iff_isSymm]
  unfold IsSymm shift
  rw [transpose_sub,transpose_smul,h.1]
  rfl

theorem regular_defect (h : Regular A k) :
    Regular (defect A k) (k^2+1-Fintype.card V) := by
  constructor
  · unfold IsSymm defect
    rw [transpose_sub,transpose_sub,transpose_add,transpose_mul,transpose_smul,transpose_one,h.1]
    rfl
  intro i
  have : (defect A k *ᵥ (fun _ => 1)) i = k^2+1-Fintype.card V := by
    rw [defect,sub_mulVec,sub_mulVec,add_mulVec,← mulVec_mulVec,reg_const h,
      reg_const h,smul_mulVec,one_mulVec,ones_mul]
    simp
    ring
  simpa [mulVec,dotProduct] using this

variable (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

omit [DecidableEq V] in
theorem reg_graph (h : G.IsRegularOfDegree d) :
    Regular (G.adjMatrix ℝ) d := by
  constructor
  · exact G.isSymm_adjMatrix
  · intro i
    have hf := G.adjMatrix_mulVec_apply i (fun _ => (1:ℝ))
    simpa [mulVec,dotProduct,h i] using hf

theorem defect_diag (h : G.IsRegularOfDegree d) (i : V) :
    defect (G.adjMatrix ℝ) d i i = 0 := by
  have sum := (reg_graph G h).2 i
  have e : (G.adjMatrix ℝ * G.adjMatrix ℝ) i i = d := by
    rw [Matrix.mul_apply,← sum]
    refine sum_congr rfl fun j _ => ?_
    rw [(reg_graph G h).1.apply i j,G.adjMatrix_apply]
    split <;> simp
  rw [defect,Matrix.sub_apply,Matrix.sub_apply,Matrix.add_apply,e]
  simp [J,adjMatrix_apply]

theorem off_defect (d : ℕ) {i j : V} (hij : i ≠ j) :
    ∃ m : ℕ, defect (G.adjMatrix ℝ) d i j =
      (m : ℝ) + G.adjMatrix ℝ i j - 1 := by
  refine ⟨(G.adjMatrix ℕ * G.adjMatrix ℕ) i j,?_⟩
  simp [defect,Matrix.mul_apply,J,hij,adjMatrix_apply]

theorem edge_nonneg (d : ℕ) (i : V) :
    0 ≤ (G.adjMatrix ℝ * defect (G.adjMatrix ℝ) d) i i := by
  rw [Matrix.mul_apply]
  apply sum_nonneg
  intro j _
  by_cases e : G.Adj i j
  · obtain ⟨m,hm⟩ := off_defect G d e.ne.symm
    rw [hm,adjMatrix_apply,adjMatrix_apply]
    simp [e,e.symm]
  · simp [adjMatrix_apply,e]

theorem integral_abs (h : G.IsRegularOfDegree d) (i j : V) :
    |defect (G.adjMatrix ℝ) d i j| ≤ (defect (G.adjMatrix ℝ) d i j)^2 := by
  by_cases e : i = j
  · subst j
    simp [defect_diag G h]
  obtain ⟨m,hm⟩ := off_defect G d e
  rw [hm,adjMatrix_apply]
  have aux : ∀ z : ℕ, |(z:ℝ)| ≤ (z:ℝ)^2 := by
    intro z
    rw [abs_of_nonneg (Nat.cast_nonneg z)]
    cases z <;> push_cast <;> nlinarith
  split
  · simpa using aux m
  · cases m with
    | zero => norm_num
    | succ m => simpa using aux m

end
end MooreGap
