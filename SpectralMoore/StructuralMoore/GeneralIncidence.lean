module

public import ClassMatrix

/-!
# Passing from incidence to the matrix on parallel classes
-/

@[expose] public section
namespace SharpMoore.General
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

structure Incidence (I A : Type) [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (k a : ℕ) where
  N : Matrix I I ℤ
  S : Matrix A I ℤ
  T : Matrix A I ℤ
  R : Matrix I A ℤ
  U : Matrix I A ℤ
  S_inv : S * R = 1
  T_inv : T * U = 1
  rows : S * Sᵀ = (a:ℤ) • (1 : Matrix A A ℤ)
  cols : T * Tᵀ = (a:ℤ) • (1 : Matrix A A ℤ)
  gram : Nᵀ * N = (k:ℤ) • (1 : Matrix I I ℤ) + Sᵀ * (unity A A - 1) * S
  dual : N * Nᵀ = (k:ℤ) • (1 : Matrix I I ℤ) + Tᵀ * (unity A A - 1) * T
  align : Tᵀ * T * N = N * (Sᵀ * S)

variable {k a : ℕ} (D : Incidence I A k a)

def Incidence.swap : Incidence I A k a where
  N := D.Nᵀ
  S := D.T
  T := D.S
  R := D.U
  U := D.R
  S_inv := D.T_inv
  T_inv := D.S_inv
  rows := D.cols
  cols := D.rows
  gram := by rw [transpose_transpose]; exact D.dual
  dual := by rw [transpose_transpose]; exact D.gram
  align := by
    have e := congrArg Matrix.transpose D.align
    simp only [transpose_mul,transpose_transpose] at e
    exact e.symm

def Incidence.Q := D.T * D.N * D.R

theorem Incidence.align₁ : D.N * D.Sᵀ = D.Tᵀ * D.Q := by
  unfold Incidence.Q
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,D.align,Matrix.mul_assoc,
    Matrix.mul_assoc,D.S_inv,Matrix.mul_one]

theorem Incidence.align₂ : D.T * D.N = D.Q * D.S := by
  have h := D.align
  rw [← Matrix.mul_assoc D.N,D.align₁,Matrix.mul_assoc,Matrix.mul_assoc] at h
  have e := congrArg (fun X => D.Uᵀ * X) h
  have hu : D.Uᵀ * D.Tᵀ = 1 := by rw [← transpose_mul,D.T_inv,transpose_one]
  simpa only [← Matrix.mul_assoc,hu,Matrix.one_mul] using e

theorem Incidence.quotient :
    D.Qᵀ * D.Q = (k:ℤ) • (1 : Matrix A A ℤ) + (a:ℤ) • (unity A A - 1) := by
  have eq : D.Qᵀ * D.Q = D.Rᵀ * (D.Nᵀ * D.N) * D.Sᵀ := by
    calc
      _ = (D.T * D.N * D.R)ᵀ * D.Q := rfl
      _ = _ := by
        rw [transpose_mul,transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,
          ← D.align₁]
        simp only [Matrix.mul_assoc]
  rw [eq,D.gram,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,← transpose_mul,D.S_inv,transpose_one]
  simp only [← Matrix.mul_assoc]
  rw [← transpose_mul,D.S_inv,transpose_one,Matrix.one_mul,Matrix.mul_assoc,
    D.rows,Matrix.mul_smul,Matrix.mul_one]

theorem align_from_gram (N : Matrix I I ℤ) (g t : I → A)
    (hN : Nᵀ * N = (k:ℤ) • (1 : Matrix I I ℤ) + (slots g)ᵀ * (unity A A - 1) * slots g)
    (hD : N * Nᵀ = (k:ℤ) • (1 : Matrix I I ℤ) + (slots t)ᵀ * (unity A A - 1) * slots t)
    (hr : ∀ i, ∑ j, N i j = k) (hc : ∀ i, ∑ j, Nᵀ i j = k) :
    (slots t)ᵀ * slots t * N = N * ((slots g)ᵀ * slots g) := by
  have he : unity I I * N = N * unity I I := by
    ext i j
    simp only [Matrix.mul_apply,unity,of_apply,one_mul,mul_one,hr]
    exact hc j
  have ha : N * Nᵀ * N = N * (Nᵀ * N) := Matrix.mul_assoc _ _ _
  rw [hN,hD] at ha
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, slots_total,he] at ha
  exact sub_right_inj.mp (add_left_cancel ha)

end
end SharpMoore.General
