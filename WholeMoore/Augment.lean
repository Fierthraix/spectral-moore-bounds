module

public import Isotropic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Two determinant tests from an augmented incidence matrix

The first test applies the signed determinant obstruction to the stacked
column space directly. The second adjusts the first component by a linear
combination of group sums. This replaces a possibly singular group form by
a scalar matrix without changing the rank of the stack.
-/

@[expose] public section
namespace SharpMoore
open Matrix Module

variable {K I A : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

theorem stacked_square (N : Matrix I I K) (S : Matrix A I K) (C : Matrix A A K)
    (h : ℕ) (hd : Fintype.card I + Fintype.card A = 2*h)
    (hw : h ≤ (fromRows N S).rank) (hn : Nᵀ*N=Sᵀ*C*S) (hc : C.IsSymm) :
    IsSquare ((-1 : K)^h * (-C).det) := by
  let X := fromRows N S
  let D := fromBlocks (1 : Matrix I I K) 0 0 (-C)
  have hs : D.IsSymm := by
    unfold D IsSymm
    rw [fromBlocks_transpose,transpose_one,transpose_zero,transpose_zero,transpose_neg,hc.eq]
  have hg : Xᵀ * (D * X) = 0 := by
    unfold X D
    rw [transpose_fromRows,fromBlocks_mul_fromRows,fromCols_mul_fromRows,
      Matrix.one_mul,Matrix.zero_mul,Matrix.zero_mul,add_zero,zero_add,
      Matrix.neg_mul,Matrix.mul_neg,hn,Matrix.mul_assoc,add_neg_cancel]
  have hi : ∀ x ∈ X.mulVecLin.range, ∀ y ∈ X.mulVecLin.range, x ⬝ᵥ D *ᵥ y = 0 := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    rw [mulVecLin_apply,mulVecLin_apply,dotProduct_comm,dotProduct_mulVec,
      ← mulVec_transpose,mulVec_mulVec v D X,mulVec_mulVec,hg,zero_mulVec,zero_dotProduct]
  have ht := isotropic_square D X.mulVecLin.range h (by rwa [Fintype.card_sum]) hw hs hi
  unfold D at ht
  rwa [det_fromBlocks_zero₂₁,det_one,one_mul] at ht

theorem projected_square (N : Matrix I I K) (S T : Matrix A I K)
    (Q C : Matrix A A K) (a : K) (h : ℕ)
    (hd : Fintype.card I + Fintype.card A = 2*h)
    (hw : h ≤ (fromRows N S).rank) (hn : Nᵀ*N=Sᵀ*C*S)
    (ht : T*N=Q*S) (htt : T*Tᵀ=a•(1 : Matrix A A K))
    (hq : Qᵀ*Q=a•C) (ha : a ≠ 0) :
    IsSquare ((-1 : K)^h * (-a)^Fintype.card A) := by
  let B := N - a⁻¹ • (Tᵀ * (Q*S))
  let Z := B + Tᵀ*S
  have htB : T*B=0 := by
    unfold B
    rw [Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc,htt,Matrix.smul_mul,
      Matrix.one_mul,inv_smul_smul₀ ha,ht,sub_self]
  have hBt : Bᵀ*Tᵀ=0 := by
    rw [← transpose_mul,htB,transpose_zero]
  have hBN : Bᵀ*N=0 := by
    unfold B
    rw [transpose_sub,transpose_smul,transpose_mul,transpose_transpose,
      transpose_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc _ T,
      ht,Matrix.mul_assoc,← Matrix.mul_assoc Qᵀ,hq,Matrix.smul_mul,
      Matrix.mul_smul,inv_smul_smul₀ ha,hn,Matrix.mul_assoc,sub_self]
  have hBB : Bᵀ*B=0 := by
    change Bᵀ * (N - a⁻¹ • (Tᵀ * (Q*S))) = 0
    rw [Matrix.mul_sub,hBN,Matrix.mul_smul,← Matrix.mul_assoc,hBt,
      Matrix.zero_mul,smul_zero,sub_zero]
  have hZ : Zᵀ*Z = Sᵀ*(a•(1 : Matrix A A K))*S := by
    unfold Z
    rw [transpose_add,transpose_mul,transpose_transpose,Matrix.add_mul,
      Matrix.mul_add,hBB,← Matrix.mul_assoc,hBt,Matrix.zero_mul,zero_add,zero_add,
      Matrix.mul_add,Matrix.mul_assoc _ T B,htB,Matrix.mul_zero,zero_add,
      Matrix.mul_assoc _ T,← Matrix.mul_assoc T,htt,Matrix.mul_assoc]
  have hW : h ≤ (fromRows Z S).rank := by
    let L := fromBlocks (1 : Matrix I I K) (a⁻¹ • (Tᵀ*Q) - Tᵀ) 0 (1 : Matrix A A K)
    have he : L*fromRows Z S = fromRows N S := by
      unfold L Z B
      rw [fromBlocks_mul_fromRows,Matrix.one_mul,Matrix.zero_mul,Matrix.one_mul,zero_add,
        Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc Tᵀ]
      rw [add_assoc,add_comm (Tᵀ*S),sub_add_cancel,sub_add_cancel]
    exact hw.trans (he ▸ rank_mul_le_right L (fromRows Z S))
  have hz := stacked_square Z S (a•(1 : Matrix A A K)) h hd hW hZ (isSymm_one.smul a)
  rwa [← neg_smul,det_smul,det_one,mul_one] at hz

end SharpMoore
