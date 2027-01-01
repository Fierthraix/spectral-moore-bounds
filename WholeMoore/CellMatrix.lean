module

public import GeneralIncidence

/-!
# Compression to the cells of a compatible partition

The two partition matrices have integral right inverses. This yields
an integral cell matrix, avoiding inversion of the cell size modulo p.
-/

@[expose] public section

namespace MooreDensity.Cells
open Matrix SharpMoore SharpMoore.General

variable {I A J : Type} [Fintype I] [Fintype A] [Fintype J]
    [DecidableEq I] [DecidableEq A] [DecidableEq J] {k a c r : ℕ}

omit [DecidableEq A] [DecidableEq I] [Fintype A] in
theorem compress (B C : Matrix J I ℤ) (R U : Matrix I J ℤ) (N : Matrix I I ℤ)
    (hr : B * R = 1) (hu : C * U = 1) (hb : Cᵀ * C * N = N * (Bᵀ * B)) :
    ∃ M : Matrix J J ℤ, N * Bᵀ = Cᵀ * M ∧ C * N = M * B := by
  let M := C * N * R
  have h : N * Bᵀ = Cᵀ * M := by
    unfold M
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hb,Matrix.mul_assoc,
      Matrix.mul_assoc,hr,Matrix.mul_one]
  refine ⟨M,h,?_⟩
  rw [← Matrix.mul_assoc N,h,Matrix.mul_assoc,Matrix.mul_assoc] at hb
  have e := congrArg (fun X => Uᵀ * X) hb
  have ht : Uᵀ * Cᵀ = 1 := by rw [← transpose_mul,hu,transpose_one]
  simpa only [← Matrix.mul_assoc,ht,Matrix.one_mul] using e

theorem normalize (D : Incidence I A k a) (he : a = c*r) (hr : 0 < r)
    (B : Matrix J I ℤ) (S : Matrix A J ℤ) (hb : B * Bᵀ = (r:ℤ) • 1)
    (hs : D.S = S * B) : S * Sᵀ = (c:ℤ) • 1 := by
  have eq := D.rows
  rw [hs,he,Nat.cast_mul,mul_comm (c:ℤ),mul_smul,transpose_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc S B,hb,Matrix.mul_smul,
    Matrix.mul_one,Matrix.smul_mul] at eq
  ext i j
  apply mul_left_cancel₀ (show (r:ℤ) ≠ 0 by positivity)
  exact congrArg (fun X => X i j) eq

/-- The compressed Gram has a correction multiplied by the cell size. -/
theorem cell_gram (D : Incidence I A k a) (B C : Matrix J I ℤ)
    (R : Matrix I J ℤ) (S T : Matrix A J ℤ) (M : Matrix J J ℤ)
    (hr : B * R = 1) (hb : B * Bᵀ = (r:ℤ) • 1)
    (hs : D.S = S * B) (ht : D.T = T * C)
    (h1 : D.N * Bᵀ = Cᵀ * M) (h2 : C * D.N = M * B) :
    Mᵀ * M = (k:ℤ) • 1 + Sᵀ * ((r:ℤ) • (unity A A - 1)) * S ∧
    T * M = D.Q * S := by
  have hm : C * D.N * R = M := by rw [h2,Matrix.mul_assoc,hr,Matrix.mul_one]
  have e : Mᵀ * M = Rᵀ * (D.Nᵀ * D.N) * Bᵀ := by
    calc
      _ = (C * D.N * R)ᵀ * M := by rw [hm]
      _ = _ := by
        rw [transpose_mul,transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,← h1]
        simp only [Matrix.mul_assoc]
  constructor
  · rw [e,D.gram,hs,transpose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_mul,← transpose_mul,hr,transpose_one]
    simp only [← Matrix.mul_assoc]
    rw [← transpose_mul,hr,transpose_one,Matrix.one_mul,
      Matrix.mul_assoc _ B Bᵀ,hb,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,
      Matrix.smul_mul]
  · rw [← hm,← Matrix.mul_assoc,← Matrix.mul_assoc,← ht,D.align₂,hs,
      Matrix.mul_assoc,Matrix.mul_assoc,hr,Matrix.mul_one]

end MooreDensity.Cells
