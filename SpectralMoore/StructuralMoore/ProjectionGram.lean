module

public import GeneralObstruction

/-!
# Integral projection for the block incidence form

Multiplying the orthogonal projection away from the rows of T by a
clears the denominator. Adding a controlled multiple of the lifted
class rows then gives an integral change of Gram matrix.
-/

@[expose] public section
namespace MooreArithmetic
open Matrix

/-- The projected Gram matrix and the corresponding class sums.
All identities are integral, including at primes dividing a or d. -/
theorem projected_gram {I A : Type} [Fintype I] [Fintype A]
    [DecidableEq I] [DecidableEq A] (N : Matrix I I ℤ) (S T : Matrix A I ℤ)
    (C Q : Matrix A A ℤ) (a d : ℤ)
    (hN : Nᵀ * N = d • (1 : Matrix I I ℤ) + Sᵀ * C * S)
    (ht : T * N = Q * S)
    (htt : T * Tᵀ = a • (1 : Matrix A A ℤ))
    (hq : Qᵀ * Q = d • (1 : Matrix A A ℤ) + a • C) :
    ∃ Z : Matrix I I ℤ,
      Zᵀ * Z = (4 * a ^ 2 * d) • (1 : Matrix I I ℤ) +
        Sᵀ * ((a * (d - 1) ^ 2) • (1 : Matrix A A ℤ)) * S ∧
      T * Z = (a * (d + 1)) • S := by
  let B := a • N - Tᵀ * (Q * S)
  let P := Tᵀ * S
  have htb : T * B = 0 := by
    dsimp only [B]
    rw [Matrix.mul_sub, Matrix.mul_smul, ht, ← Matrix.mul_assoc, htt,
      Matrix.smul_mul, Matrix.one_mul, sub_self]
  have hbt : Bᵀ * Tᵀ = 0 := by
    rw [← transpose_mul, htb, transpose_zero]
  have hbn : Bᵀ * N = (a * d) • (1 : Matrix I I ℤ) - d • (Sᵀ * S) := by
    dsimp only [B]
    rw [transpose_sub, transpose_smul, transpose_mul, transpose_transpose,
      transpose_mul, Matrix.sub_mul, Matrix.smul_mul, hN, Matrix.mul_assoc _ T,
      ht, Matrix.mul_assoc Sᵀ Qᵀ, ← Matrix.mul_assoc Qᵀ, hq, Matrix.add_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc Sᵀ C]
    apply Matrix.ext
    intro i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hbb : Bᵀ * B = a • ((a * d) • (1 : Matrix I I ℤ) - d • (Sᵀ * S)) := by
    calc
      Bᵀ * B = Bᵀ * (a • N - Tᵀ * (Q * S)) := rfl
      _ = _ := by
        rw [Matrix.mul_sub, Matrix.mul_smul, hbn, ← Matrix.mul_assoc, hbt,
          Matrix.zero_mul, sub_zero]
  have hbp : Bᵀ * P = 0 := by
    rw [show P = Tᵀ * S from rfl, ← Matrix.mul_assoc, hbt, Matrix.zero_mul]
  have hpb : Pᵀ * B = 0 := by
    dsimp only [P]
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, htb, Matrix.mul_zero]
  have htp : T * P = a • S := by
    dsimp only [P]
    rw [← Matrix.mul_assoc, htt, Matrix.smul_mul, Matrix.one_mul]
  have hpp : Pᵀ * P = a • (Sᵀ * S) := by
    calc
      Pᵀ * P = (Tᵀ * S)ᵀ * P := rfl
      _ = _ := by
        rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, htp, Matrix.mul_smul]
  refine ⟨(2 : ℤ) • B + (d + 1) • P, ?_, ?_⟩
  · simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, hbb, hbp, hpb, hpp, Matrix.mul_one,
      smul_zero, add_zero, zero_add]
    apply Matrix.ext
    intro i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, htb, htp, smul_zero,
      zero_add, ← mul_smul, mul_comm]

end MooreArithmetic
