module

public import GeneralDet

/-!
# The full incidence determinant

Move the low-rank correction from the incidence matrix to the class matrix.
This keeps the power of k lost in the quotient test.
-/

@[expose] public section
namespace SharpMoore.General
open Matrix

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

/-- Sylvester's identity for scalar shifts of rectangular products. -/
theorem det_scalar_add_mul {K : Type} [Field K] (u : K) (hu : u ≠ 0)
    (h : Fintype.card A ≤ Fintype.card I) (X : Matrix I A K) (Y : Matrix A I K) :
    (u • (1 : Matrix I I K) + X * Y).det =
      u ^ (Fintype.card I - Fintype.card A) * (u • (1 : Matrix A A K) + Y * X).det := by
  have h₁ : u • (1 : Matrix I I K) + X * Y =
      u • (1 + (u⁻¹ • X) * Y) := by
    rw [Matrix.smul_mul,smul_add,smul_smul,mul_inv_cancel₀ hu,one_smul]
  have h₂ : u • (1 : Matrix A A K) + Y * X =
      u • (1 + Y * (u⁻¹ • X)) := by
    rw [Matrix.mul_smul,smul_add,smul_smul,mul_inv_cancel₀ hu,one_smul]
  rw [h₁,h₂,det_smul,det_smul,det_one_add_mul_comm,← mul_assoc,← pow_add,Nat.sub_add_cancel h]

variable {k a : ℕ}

theorem Incidence.incidence_square (D : Incidence I A k a) (K : Type) [Field K]
    (hk : 1 ≤ k) (ha : 1 < Fintype.card A) (hb : Fintype.card A * a = k*(k-1)+a)
    (hi : Fintype.card I = k*(k-1)+a) (hpos : 1 ≤ a) (hn : (k:K) ≠ 0) :
    IsSquare ((k:K)^(k*(k-1)+a-Fintype.card A) * (((k:K)-a)^(Fintype.card A-1) * (k:K)^2)) := by
  let f := Int.castRingHom K
  have hbi : Fintype.card A ≤ Fintype.card I := by
    rw [hi,← hb]
    exact Nat.le_mul_of_pos_right _ hpos
  have he : Fintype.card A * a + k = k^2 + a := by
    nlinarith [congrArg (k * ·) (Nat.sub_add_cancel hk)]
  have he' : (Fintype.card A:K) * a + k = (k:K)^2 + a := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] using congrArg (Nat.cast : ℕ → K) he
  have hs : (k:K) - a + (Fintype.card A:K)*a = (k:K)^2 := by
    linear_combination he'
  let C := Matrix.of (fun (_ _ : A) => (1:K)) - 1
  have hu : (unity A A).map f = Matrix.of (fun (_ _ : A) => (1:K)) := by
    ext i j
    exact map_one f
  have hg : (D.N.map f)ᵀ * D.N.map f =
      (k:K) • (1 : Matrix I I K) + (D.S.map f)ᵀ * C * D.S.map f := by
    rw [← transpose_map,← Matrix.map_mul,D.gram,Matrix.map_add f (map_add f),
      Matrix.map_smul' f _ _ (map_mul f),Matrix.map_mul,Matrix.map_mul,
      Matrix.map_sub f (map_sub f),Matrix.map_one f (map_zero f) (map_one f),
      Matrix.map_one f (map_zero f) (map_one f),hu,transpose_map]
    simp only [f,Int.coe_castRingHom,Int.cast_natCast,C]
  have hr : D.S.map f * (D.S.map f)ᵀ = (a:K) • (1 : Matrix A A K) := by
    rw [← transpose_map,← Matrix.map_mul,D.rows,Matrix.map_smul' f _ _ (map_mul f),
      Matrix.map_one f (map_zero f) (map_one f)]
    simp only [f,Int.coe_castRingHom,Int.cast_natCast]
  have hc : (k:K) • (1 : Matrix A A K) + D.S.map f * ((D.S.map f)ᵀ * C) =
      ((k:K)-a) • (1 : Matrix A A K) + (a:K) • Matrix.of (fun (_ _ : A) => (1:K)) := by
    rw [← Matrix.mul_assoc,hr,Matrix.smul_mul,Matrix.one_mul,sub_smul]
    unfold C
    rw [smul_sub]
    abel
  have hd := congrArg Matrix.det hg
  rw [det_mul,det_transpose,det_scalar_add_mul _ hn hbi,hc,det_constant_add ha,hs,hi] at hd
  exact ⟨_,hd.symm⟩

end SharpMoore.General

