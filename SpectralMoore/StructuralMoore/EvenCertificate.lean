module

public import EvenPlateau

/-!
# Constant-size candidate checks after one binary matrix product

If BA differs from the identity by a matrix of rank at most one, each
right side leaves at most two vectors to consider. For the homogeneous
system one of them is zero, which is excluded in advance.
-/

@[expose] public section
namespace MooreArithmetic
open Matrix SharpMoore.General

/-- Elementary product certificate for the two binary right sides. -/
theorem even_certificate {m : ℕ}
    (B : Matrix m.primeFactors m.primeFactors (ZMod 2))
    (v w : m.primeFactors → ZMod 2)
    (hBA : B * evenLap m.primeFactors = 1 - Matrix.of (fun i j => v i * w j))
    (hzero : v ≠ 0 → evenLap m.primeFactors *ᵥ v = 0 →
      let u := supportProduct m.primeFactors v
      u % 4 ≠ 1 ∧ ¬IsSquare (2*m - 2*(m/u)))
    (hone : ∀ t : ZMod 2,
      let z := (B *ᵥ evenTarget m.primeFactors true) + t • v
      evenLap m.primeFactors *ᵥ z = evenTarget m.primeFactors true →
        supportProduct m.primeFactors z % 4 ≠ 3) :
    EvenCriterion m := by
  intro z hz
  let t := w ⬝ᵥ z
  have hmul : Matrix.of (fun i j => v i * w j) *ᵥ z = t • v := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc, ← Finset.mul_sum,
      Pi.smul_apply, smul_eq_mul, t]
    rw [mul_comm]
  have he : z = (B *ᵥ evenLap m.primeFactors *ᵥ z) + t • v := by
    rw [Matrix.mulVec_mulVec, hBA, Matrix.sub_mulVec, Matrix.one_mulVec, hmul, sub_add_cancel]
  constructor
  · intro h
    change evenLap m.primeFactors *ᵥ z = 0 at h
    rw [h, Matrix.mulVec_zero, zero_add] at he
    have ht : t = 1 := by
      have hb : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      exact (hb t).resolve_left (fun hh => hz (by rw [he, hh, zero_smul]))
    rw [ht, one_smul] at he
    rw [he] at hz h ⊢
    exact hzero hz h
  · intro h
    rw [h] at he
    have h' := hone t
    dsimp only at h'
    rw [← he] at h'
    exact h' h

/-- The interval maximum follows using one binary matrix identity,
a homogeneous candidate and at most two inhomogeneous candidates. -/
theorem even_certificate_plateau {m p : ℕ} (hsize : 9 ≤ m) (hm : Odd m) (hs : Squarefree m)
    (hq : (2*m-1).Prime) (hp : p.Prime) (hdp : p ∣ m) (hp4 : p%4 = 3)
    (B : Matrix m.primeFactors m.primeFactors (ZMod 2))
    (v w : m.primeFactors → ZMod 2)
    (hBA : B * evenLap m.primeFactors = 1 - Matrix.of (fun i j => v i * w j))
    (hzero : v ≠ 0 → evenLap m.primeFactors *ᵥ v = 0 →
      let u := supportProduct m.primeFactors v
      u % 4 ≠ 1 ∧ ¬IsSquare (2*m - 2*(m/u)))
    (hone : ∀ t : ZMod 2,
      let z := (B *ᵥ evenTarget m.primeFactors true) + t • v
      evenLap m.primeFactors *ᵥ z = evenTarget m.primeFactors true →
        supportProduct m.primeFactors z % 4 ≠ 3) :
    Plateau (2*m) :=
  even_plateau hsize hm hs hq hp hdp hp4 (even_certificate B v w hBA hzero hone)

end MooreArithmetic
