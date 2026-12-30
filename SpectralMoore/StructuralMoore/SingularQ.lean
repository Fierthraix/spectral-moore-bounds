module

public import OddMultiplier
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Nondegenerate quotient obstruction at shared prime factors

Write d = k − a. When both a and d have odd valuation at p, the ordinary
rank-one coefficient a vanishes modulo p. Replacing Q by sQ − aJ, where
s is its constant sum, changes the coefficient to −ad. The square part can
then be moved into the appended row, leaving a nonzero unit in the form.
-/

@[expose] public section
namespace MooreArithmetic
noncomputable section
open Matrix SharpMoore SharpMoore.General

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- Move a square factor of the coefficient into the auxiliary rows. -/
theorem strip_scalar (L : Matrix I I ℤ) (S T : Matrix A I ℤ) (b c r t d : ℤ)
    (hg : Lᵀ * L = t • (1 : Matrix I I ℤ) - (c*r*r) • (Sᵀ * S))
    (hl : T * L = d • S) (ht : T * Tᵀ = b • (1 : Matrix A A ℤ))
    (hd : d*d = t-c*r*r*b)
    (p : ℕ) [Fact p.Prime] (u : ℤ) (v h : ℕ)
    (hn : Fintype.card I + Fintype.card A = 2*h)
    (hf : t = (p:ℤ)^(2*v+1)*u) (hu : (u:ZMod p) ≠ 0) :
    IsSquare ((-1:ZMod p)^h * (c:ZMod p)^Fintype.card A) := by
  let C := (-c) • (1 : Matrix A A ℤ)
  let Q := d • (1 : Matrix A A ℤ)
  have hg' : Lᵀ * L = t • (1 : Matrix I I ℤ) + (r • S)ᵀ * C * (r • S) := by
    unfold C
    rw [hg, transpose_smul, Matrix.mul_smul _ (-c), Matrix.mul_one, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, neg_mul, neg_mul,
      neg_smul, sub_eq_add_neg]
  have hl' : (r • T) * L = Q * (r • S) := by
    unfold Q
    rw [Matrix.smul_mul, hl, Matrix.smul_mul, Matrix.one_mul, smul_comm]
  have ht' : (r • T) * (r • T)ᵀ = (r*r*b) • (1 : Matrix A A ℤ) := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ht, smul_smul, smul_smul]
  have hq : Q * Qᵀ = t • (1 : Matrix A A ℤ) + (r*r*b) • C := by
    unfold Q C
    rw [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      smul_smul, ← add_smul, hd]
    congr 1
    ring
  have hc : Q * C = C * Q := by
    unfold Q C
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_comm]
  have h₀ := direct L (r • S) (r • T) C Q (r*r*b) t (isSymm_one.smul _)
    hg' hl' ht' hq hc p u v h hn hf hu
  let f := Int.castRingHom (ZMod p)
  unfold C at h₀
  rw [Matrix.map_smul' f _ _ (map_mul f), Matrix.map_one f (map_zero f) (map_one f),
    ← neg_smul, map_neg, neg_neg, det_smul, det_one, mul_one] at h₀
  exact h₀

/-- A signed multiplier remains odd at the same prime after multiplication
by a nonzero square, even when the prime divides that square. -/
theorem odd_factor_mul_sq (p : ℕ) [Fact p.Prime] (s d x : ℤ) (i : ℕ)
    (hs : s ≠ 0) (hx : d = (p:ℤ)^(2*i+1)*x) (hu : (x : ZMod p) ≠ 0) :
    ∃ (u : ℤ) (v : ℕ), s*s*d = (p:ℤ)^(2*v+1)*u ∧ (u:ZMod p) ≠ 0 := by
  obtain ⟨j, y, hy, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Int.natAbs_ne_zero.mpr hs) p (Fact.out : Nat.Prime p).ne_one
  have hy' : (y : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.natCast_eq_zero_iff]
  refine ⟨(y:ℤ)*y*x, i+j, ?_, ?_⟩
  · rw [← Int.natAbs_mul_self' s, he, Nat.cast_mul, Nat.cast_pow, hx]
    ring
  · rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast]
    exact mul_ne_zero (mul_ne_zero hy' hy') hu

private theorem rotate_quotient (Q : Matrix A A ℤ) (S : Matrix Unit A ℤ) (a b d s : ℤ)
    (hg : Qᵀ * Q = d • (1 : Matrix A A ℤ) + a • (Sᵀ * S))
    (hs : S * Q = s • S) (he : s*s = d + a*b)
    (ht : S * Sᵀ = b • (1 : Matrix Unit Unit ℤ)) :
    ∃ L : Matrix A A ℤ, S * L = d • S ∧
      Lᵀ * L = (s*s*d) • (1 : Matrix A A ℤ) - (d*a) • (Sᵀ * S) := by
  let J := Sᵀ * S
  let L := s • Q - a • J
  have hj : S * J = b • S := by
    unfold J
    rw [← Matrix.mul_assoc, ht, Matrix.smul_mul, Matrix.one_mul]
  have hl : S * L = d • S := by
    unfold L
    rw [Matrix.mul_sub, Matrix.mul_smul, hs, Matrix.mul_smul, hj,
      smul_smul, smul_smul, he, add_smul, add_sub_cancel_right]
  have hqj : Qᵀ * J = s • J := by
    unfold J
    rw [← Matrix.mul_assoc, ← transpose_mul, hs, transpose_smul, Matrix.smul_mul]
  have hql : Qᵀ * L = (s*d) • (1 : Matrix A A ℤ) := by
    unfold L
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, hg, hqj,
      smul_add, smul_smul, smul_comm s a, add_sub_cancel_right]
  have hjl : Jᵀ * L = d • J := by
    unfold J
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, hl, Matrix.mul_smul]
  refine ⟨L, hl, ?_⟩
  change (s • Q - a • J)ᵀ * L = _
  rw [transpose_sub, transpose_smul, transpose_smul, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.smul_mul, hql, hjl, smul_smul, smul_smul,
    ← mul_assoc, mul_comm a d]

/-- A unit-valued quotient obstruction for a shared odd prime factor of
the class size and the quotient multiplier. It applies even if both
the class size and the number of classes vanish modulo the prime. -/
theorem singular_quotient [Nonempty A] {k a : ℕ} (D : Incidence I A k a)
    (ha : 0 < a) (hka : a < k) (p : ℕ) [Fact p.Prime] (x y : ℤ) (i j h : ℕ)
    (hd : Fintype.card A + 1 = 2*h) (hx : (k:ℤ)-a = (p:ℤ)^(2*i+1)*x)
    (hy : (a:ℤ) = (p:ℤ)^(2*j+1)*y) (hu : (x : ZMod p) ≠ 0) :
    IsSquare ((-1:ZMod p)^h * ((x:ZMod p) * (y:ZMod p))) := by
  let d : ℤ := (k:ℤ)-a
  let b : ℤ := Fintype.card A
  let S := unity Unit A
  let r : ℤ := (p:ℤ)^(i+j+1)
  have hr : x*y*r*r = d*a := by
    unfold d r
    rw [hx, hy]
    ring
  obtain ⟨s,hs,he⟩ := D.quotient_total ha
  change s*s = d + a*b at he
  have hpos : 0 < d := by unfold d; omega
  have hs' : s ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at he
    have hb : 0 ≤ b := Int.natCast_nonneg _
    exact (show 0 < d + a*b by positivity).ne he
  have hg : D.Qᵀ * D.Q = d • (1 : Matrix A A ℤ) + (a:ℤ) • (Sᵀ * S) := by
    rw [D.stack_gram, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have ht : S * Sᵀ = b • (1 : Matrix Unit Unit ℤ) := by
    ext i j
    simp [Matrix.mul_apply, S, b, unity]
  obtain ⟨L, hl, hL⟩ := rotate_quotient D.Q S a b d s hg hs he ht
  obtain ⟨u,v,hf,hn⟩ := odd_factor_mul_sq p s d x i hs' hx hu
  have hd' : d*d = s*s*d-x*y*r*r*b := by rw [he, hr]; ring
  have hdim : Fintype.card A + Fintype.card Unit = 2*h := by rwa [Fintype.card_unit]
  have h₀ := strip_scalar L S S b (x*y) r (s*s*d) d
    (by rwa [hr]) hl ht hd' p u v h hdim hf hn
  rwa [Fintype.card_unit, pow_one, Int.cast_mul] at h₀

end
end MooreArithmetic
