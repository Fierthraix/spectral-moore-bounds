module

public import ClassMatrix
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.FieldTheory.Finite.Basic

/-!
# The determinant obstruction on the quotient at degree 30

A single modulus suffices for all three cases with even group size below 15.
For a = 2, 6, 10, the Gram determinants modulo 13 are 11, 7, 2 respectively.
-/

@[expose] public section
namespace SharpMoore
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

theorem quotient_test {K A : Type} [Field K] [Fintype A] [DecidableEq A]
    (Q : Matrix A A ℤ) (a : ℕ)
    (hQ : Qᵀ*Q=(30:ℤ)•(1 : Matrix A A ℤ) + (a:ℤ)•(unity A A - 1))
    (d c : K) (hd : d = (30:K)-a) (hc : d*c = (a:K))
    (hns : ∀ x : K, x*x ≠ d^Fintype.card A * (1 + (Fintype.card A : K)*c)) : False := by
  let f := Int.castRingHom K
  have hg : (Q.map f)ᵀ * Q.map f =
      d • (1 + c • Matrix.of (fun (_ _ : A) => (1:K))) := by
    have hu : (unity A A).map f = Matrix.of (fun (_ _ : A) => (1:K)) := by
      ext i j
      exact map_one f
    rw [← transpose_map,← Matrix.map_mul,hQ,Matrix.map_add f (map_add f),
      Matrix.map_smul' f _ _ (map_mul f),Matrix.map_smul' f _ _ (map_mul f),
      Matrix.map_sub f (map_sub f),Matrix.map_one f (map_zero f) (map_one f),hu,
      smul_add,smul_smul,hc,hd,sub_smul,smul_sub]
    norm_num [f]
    abel
  have he := congrArg Matrix.det hg
  rw [det_mul,det_transpose,det_smul,det_ones_add] at he
  exact hns _ he

theorem quotient_excludes {A : Type} [Fintype A] [DecidableEq A] (Q : Matrix A A ℤ)
    (a : ℕ) (hb : Fintype.card A * a = 870+a)
    (hQ : Qᵀ*Q=(30:ℤ)•(1 : Matrix A A ℤ) + (a:ℤ)•(unity A A - 1))
    (ha : a = 2 ∨ a = 6 ∨ a = 10) : False := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  rcases ha with rfl|rfl|rfl
  · apply quotient_test Q 2 hQ (2:ZMod 13) 1 (by decide) (by decide)
    rw [show Fintype.card A = 436 by omega]
    decide
  · apply quotient_test Q 6 hQ (11:ZMod 13) 10 (by decide) (by decide)
    rw [show Fintype.card A = 146 by omega]
    decide
  · apply quotient_test Q 10 hQ (7:ZMod 13) 7 (by decide) (by decide)
    rw [show Fintype.card A = 88 by omega]
    decide

end SharpMoore
