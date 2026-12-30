module

public import GeneralIncidence
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Quotient determinant tests over arbitrary fields
-/

@[expose] public section
namespace SharpMoore.General
open Matrix

theorem det_ones_add {K A : Type} [Field K] [Fintype A] [DecidableEq A] (c : K) :
    (1 + c • Matrix.of (fun (_ _ : A) => (1:K))).det = 1 + (Fintype.card A : K) * c := by
  have he : c • Matrix.of (fun (_ _ : A) => (1:K)) =
      replicateCol Unit (fun _ : A => c) * replicateRow Unit (fun _ : A => (1:K)) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [he,det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct]

theorem det_ones_sub {K A : Type} [Field K] [Fintype A] [DecidableEq A] :
    (1 - Matrix.of (fun (_ _ : A) => (1:K))).det = 1 - (Fintype.card A : K) := by
  simpa [sub_eq_add_neg] using det_ones_add (A := A) (-1:K)


/-- The determinant of a scalar matrix plus a constant matrix, including the
singular case in which the scalar vanishes in the chosen field. -/
theorem det_constant_add {K A : Type} [Field K] [Fintype A] [DecidableEq A]
    (h : 1 < Fintype.card A) (d c : K) :
    (d • (1 : Matrix A A K) + c • Matrix.of (fun (_ _ : A) => (1:K))).det =
      d^(Fintype.card A - 1) * (d + (Fintype.card A : K) * c) := by
  by_cases hd : d = 0
  · subst d
    have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp h
    obtain ⟨i,j,hij⟩ := exists_pair_ne A
    rw [zero_smul,zero_add,zero_pow (by omega : Fintype.card A - 1 ≠ 0),zero_mul]
    exact Matrix.det_zero_of_row_eq hij rfl
  have e : d • (1 : Matrix A A K) + c • Matrix.of (fun (_ _ : A) => (1:K)) =
      d • (1 + (c/d) • Matrix.of (fun (_ _ : A) => (1:K))) := by
    rw [smul_add,smul_smul,mul_div_cancel₀ _ hd]
  rw [e,det_smul,det_ones_add]
  have hp : d^Fintype.card A = d^(Fintype.card A - 1) * d := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [hp]
  field_simp

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] {k a : ℕ}

/-- The quotient Gram matrix is (k-a)I + aJ. Its determinant gives a square
condition with no restriction on the characteristic of the test field. -/
theorem Incidence.quotient_square (D : Incidence I A k a) (K : Type) [Field K]
    (hk : 1 ≤ k) (ha : 1 < Fintype.card A) (hb : Fintype.card A * a = k*(k-1)+a) :
    IsSquare (((k:K)-a)^(Fintype.card A-1) * (k:K)^2) := by
  let f := Int.castRingHom K
  have he : Fintype.card A * a + k = k^2 + a := by
    nlinarith [congrArg (k * ·) (Nat.sub_add_cancel hk)]
  have he' : (Fintype.card A:K) * a + k = (k:K)^2 + a := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] using congrArg (Nat.cast : ℕ → K) he
  have hs : (k:K) - a + (Fintype.card A:K)*a = (k:K)^2 := by
    linear_combination he'
  have hg : (D.Q.map f)ᵀ * D.Q.map f =
      ((k:K)-a) • (1 : Matrix A A K) + (a:K) • Matrix.of (fun (_ _ : A) => (1:K)) := by
    have hu : (unity A A).map f = Matrix.of (fun (_ _ : A) => (1:K)) := by
      ext i j
      exact map_one f
    rw [← transpose_map,← Matrix.map_mul,D.quotient,Matrix.map_add f (map_add f),
      Matrix.map_smul' f _ _ (map_mul f),Matrix.map_smul' f _ _ (map_mul f),
      Matrix.map_sub f (map_sub f),Matrix.map_one f (map_zero f) (map_one f),hu,sub_smul,smul_sub]
    simp only [f,Int.coe_castRingHom,Int.cast_natCast]
    abel
  have ht := congrArg Matrix.det hg
  rw [det_mul,det_transpose,det_constant_add ha,hs] at ht
  exact ⟨_,ht.symm⟩

end SharpMoore.General
