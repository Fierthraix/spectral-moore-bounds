module

public import GeneralObstruction
/-!
# Integral similarities of augmented incidence forms
-/

@[expose] public section
namespace MooreArithmetic
noncomputable section
open Matrix SharpMoore SharpMoore.General

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable (N : Matrix I I ℤ) (S T : Matrix A I ℤ) (C Q : Matrix A A ℤ) (a d : ℤ)

def aug (I : Type) [DecidableEq I] (C : Matrix A A ℤ) :=
  fromBlocks (1 : Matrix I I ℤ) 0 0 (-C)

/-- A completion of the incidence matrix to an exact integral similarity.
The identity holds over the integers before reduction at any prime. -/
theorem block_similarity
    (hc : C.IsSymm) (hn : Nᵀ*N=d•(1 : Matrix I I ℤ) + Sᵀ*C*S)
    (ht : T*N=Q*S) (htt : T*Tᵀ=a•(1 : Matrix A A ℤ))
    (hq : Q*Qᵀ=d•(1 : Matrix A A ℤ) + a•C) (hqc : Q*C=C*Q) :
    ∃ X : Matrix (I ⊕ A) (I ⊕ A) ℤ, Xᵀ * aug I C * X = d • aug I C := by
  refine ⟨fromBlocks N (Tᵀ*C) S Qᵀ,?_⟩
  have hb : Qᵀ*C=C*Qᵀ := by
    simpa only [transpose_mul,hc.eq] using congrArg Matrix.transpose hqc.symm
  have e₁ : Nᵀ*(Tᵀ*C)=Sᵀ*C*Qᵀ := by
    rw [← Matrix.mul_assoc,← transpose_mul,ht,transpose_mul,Matrix.mul_assoc,hb,Matrix.mul_assoc]
  have e₂ : C*T*N = Q*C*S := by
    rw [Matrix.mul_assoc,ht,← Matrix.mul_assoc,hqc]
  have e₃ : C*T*(Tᵀ*C)= a • (C*C) := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc T,htt,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]
  have e₄ : Q*C*Qᵀ=d • C + a • (C*C) := by
    rw [hqc,Matrix.mul_assoc,hq,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul]
  unfold aug
  rw [fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply,fromBlocks_smul]
  simp only [transpose_mul,transpose_transpose,hc.eq,Matrix.mul_one,
    Matrix.mul_zero,add_zero,zero_add,Matrix.mul_neg,Matrix.neg_mul,
    hn,e₁,e₂,e₃,e₄,smul_zero,smul_neg]
  congr 1 <;> abel

end
end MooreArithmetic

