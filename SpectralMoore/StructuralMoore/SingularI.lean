module

public import SingularQ

/-!
# Signed determinants for the unit parts of the class size and multiplier

Project the incidence matrix onto the subspace of zero class sums, clearing
denominators by the class size. Retain either none or one copy of the lifted
class rows to obtain a nonsingular augmented form for either parity.
-/

@[expose] public section
namespace MooreArithmetic
noncomputable section
open Matrix SharpMoore SharpMoore.General

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {k a : ℕ} (D : Incidence I A k a)
include D

private theorem class_projection (w : ℤ) :
    ∃ L : Matrix I I ℤ, D.T * L = ((a:ℤ)*w) • D.S ∧
      Lᵀ * L = ((a:ℤ)*a*k) • (1 : Matrix I I ℤ) -
        ((a:ℤ)*(k-w*w)) • (D.Sᵀ * D.S) := by
  let H := (a:ℤ) • (1 : Matrix I I ℤ) - D.Sᵀ * D.S
  let P := D.N * H
  let B := D.Tᵀ * D.S
  have hs : D.S * H = 0 := by
    unfold H
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc,
      D.rows, Matrix.smul_mul, Matrix.one_mul, sub_self]
  have ht : D.T * P = 0 := by
    unfold P
    rw [← Matrix.mul_assoc, D.align₂, Matrix.mul_assoc, hs, Matrix.mul_zero]
  have hn : D.Nᵀ * P = (k:ℤ) • H := by
    unfold P
    rw [← Matrix.mul_assoc, D.gram, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_assoc, hs, Matrix.mul_zero, add_zero]
  have hH : Hᵀ * H = (a:ℤ) • H := by
    change ((a:ℤ) • (1 : Matrix I I ℤ) - D.Sᵀ * D.S)ᵀ * H = _
    rw [transpose_sub, transpose_smul, transpose_one, transpose_mul, transpose_transpose,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc, hs,
      Matrix.mul_zero, sub_zero]
  have hp : Pᵀ * P = (k:ℤ) • (a:ℤ) • H := by
    change (D.N * H)ᵀ * P = _
    rw [transpose_mul, Matrix.mul_assoc, hn, Matrix.mul_smul, hH]
  have hb : D.T * B = (a:ℤ) • D.S := by
    unfold B
    rw [← Matrix.mul_assoc, D.cols, Matrix.smul_mul, Matrix.one_mul]
  have hbp : Bᵀ * P = 0 := by
    unfold B
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ht, Matrix.mul_zero]
  have hpb : Pᵀ * B = 0 := by rw [← transpose_transpose B, ← transpose_mul, hbp, transpose_zero]
  have hbb : Bᵀ * B = (a:ℤ) • (D.Sᵀ * D.S) := by
    change (D.Tᵀ * D.S)ᵀ * B = _
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, hb, Matrix.mul_smul]
  refine ⟨P + w • B, ?_, ?_⟩
  · rw [Matrix.mul_add, ht, Matrix.mul_smul, hb, zero_add, smul_smul, mul_comm]
  · simp only [transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, hp, hpb, hbp, hbb, smul_zero, add_zero, zero_add]
    unfold H
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring

private theorem incidence_unit (ha : 0 < a) (p : ℕ) [Fact p.Prime]
    (x c r w : ℤ) (i h : ℕ) (hd : Fintype.card I + Fintype.card A = 2*h)
    (hx : (k:ℤ) = (p:ℤ)^(2*i+1)*x) (hu : (x : ZMod p) ≠ 0)
    (hr : c*r*r = (a:ℤ)*(k-w*w)) :
    IsSquare ((-1:ZMod p)^h * (c:ZMod p)^Fintype.card A) := by
  obtain ⟨L, hl, hg⟩ := class_projection D w
  obtain ⟨u, v, hf, hn⟩ := odd_factor_mul_sq p a k x i (by positivity) hx hu
  exact strip_scalar L D.S D.T a c r ((a:ℤ)*a*k) ((a:ℤ)*w)
    (by rwa [hr]) hl D.cols (by rw [hr]; ring) p u v h hd hf hn

/-- Odd valuations in the degree and the class size. -/
theorem singular_incidence (ha : 0 < a) (p : ℕ) [Fact p.Prime]
    (x y : ℤ) (i j h : ℕ) (hd : Fintype.card I + Fintype.card A = 2*h)
    (hx : (k:ℤ) = (p:ℤ)^(2*i+1)*x) (hy : (a:ℤ) = (p:ℤ)^(2*j+1)*y)
    (hu : (x : ZMod p) ≠ 0) :
    IsSquare ((-1:ZMod p)^h * ((x:ZMod p) * (y:ZMod p))^Fintype.card A) := by
  have h₀ := incidence_unit D ha p x (x*y) ((p:ℤ)^(i+j+1)) 0 i h hd hx hu
    (by rw [hx, hy]; ring)
  rwa [Int.cast_mul] at h₀

/-- Odd valuation in the degree and even valuation in the class size. -/
theorem even_incidence (ha : 0 < a) (p : ℕ) [Fact p.Prime]
    (x y : ℤ) (i j h : ℕ) (hd : Fintype.card I + Fintype.card A = 2*h)
    (hx : (k:ℤ) = (p:ℤ)^(2*i+1)*x) (hy : (a:ℤ) = (p:ℤ)^(2*j)*y)
    (hu : (x : ZMod p) ≠ 0) :
    IsSquare ((-1:ZMod p)^h * (-(y:ZMod p))^Fintype.card A) := by
  have h₀ := incidence_unit D ha p x (((k:ℤ)-1)*y) ((p:ℤ)^j) 1 i h hd hx hu
    (by rw [hy]; ring)
  have hk : ((k:ℤ) : ZMod p) = 0 := by rw [hx]; simp
  rwa [Int.cast_mul, Int.cast_sub, hk, Int.cast_one, zero_sub, neg_one_mul] at h₀

/-- Odd valuation in the quotient multiplier and even valuation in the class size. -/
theorem even_quotient [Nonempty A] (ha : 0 < a) (p : ℕ) [Fact p.Prime]
    (x y : ℤ) (i j h : ℕ) (hd : Fintype.card A + 1 = 2*h)
    (hx : (k:ℤ)-a = (p:ℤ)^(2*i+1)*x) (hy : (a:ℤ) = (p:ℤ)^(2*j)*y)
    (hu : (x : ZMod p) ≠ 0) :
    IsSquare ((-1:ZMod p)^h * (-(y:ZMod p))) := by
  let S := unity Unit A
  let r : ℤ := (p:ℤ)^j
  have hr : (-y)*r*r = -(a:ℤ) := by unfold r; rw [hy]; ring
  obtain ⟨s,hs,he⟩ := D.quotient_total ha
  have hg : D.Qᵀ * D.Q = ((k:ℤ)-a) • (1 : Matrix A A ℤ) - (-y*r*r) • (Sᵀ * S) := by
    rw [hr, neg_smul, sub_neg_eq_add, D.stack_gram, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]
  have ht : S * Sᵀ = (Fintype.card A:ℤ) • (1 : Matrix Unit Unit ℤ) := by
    ext i j
    simp [Matrix.mul_apply, S, unity]
  have h₀ := strip_scalar D.Q S S (Fintype.card A) (-y) r ((k:ℤ)-a) s
    hg hs ht (by rw [hr, neg_mul, sub_neg_eq_add, he]) p x i h
    (by rwa [Fintype.card_unit]) hx hu
  rwa [Fintype.card_unit, pow_one, Int.cast_neg] at h₀

end
end MooreArithmetic
