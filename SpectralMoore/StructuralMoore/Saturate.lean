module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Integral saturation at a prime

Use a common column operation on two integral matrices to divide out a shared
kernel vector modulo a prime. Minimality of the absolute value of the first
determinant then gives a pair with jointly injective reduction.
-/

@[expose] public section
namespace MooreArithmetic
open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

/-- Replacing column `j` with `M *ᵥ w` preserves the determinant when `w j = 1`.
If the new column vanishes modulo `p`, divide the entire column by `p`. -/
private theorem divide_column (M : Matrix I I ℤ) (w : I → ℤ) (j : I) (hw : w j = 1)
    (hz : M.map (Int.castRingHom (ZMod p)) *ᵥ (Int.castRingHom (ZMod p) ∘ w) = 0) :
    ∃ M' : Matrix I I ℤ,
      M' * diagonal (fun i => if i = j then (p : ℤ) else 1) =
        M * (1 : Matrix I I ℤ).updateCol j w ∧
      (p : ℤ) * M'.det = M.det := by
  have hd (i : I) : (p : ℤ) ∣ (M *ᵥ w) i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change (Int.castRingHom (ZMod p)) ((M *ᵥ w) i) = 0
    rw [RingHom.map_mulVec, hz]
    rfl
  choose v hv using hd
  have hv' : M *ᵥ w = (p : ℤ) • v := funext hv
  refine ⟨M.updateCol j v, ?_, ?_⟩
  · rw [mul_updateCol, Matrix.mul_one, hv']
    ext i k
    rw [mul_diagonal, updateCol_apply, updateCol_apply]
    by_cases hk : k = j
    · simp [hk, mul_comm]
    · simp [hk]
  · have hdet := det_updateCol_sum M j w
    have hcol : (fun i => ∑ k, w k • M i k) = M *ᵥ w := by
      funext i
      simp only [mulVec, dotProduct, smul_eq_mul, mul_comm]
    rw [hcol, hv', det_updateCol_smul, hw, one_smul] at hdet
    exact hdet

omit [DecidableEq I] in
private theorem change_columns (M U A : Matrix I I ℤ) :
    (M * A)ᵀ * U * (M * A) = Aᵀ * (Mᵀ * U * M) * A := by
  simp only [transpose_mul, Matrix.mul_assoc]

private theorem cancel_diagonal (D : I → ℤ) (hnz : ∀ i, D i ≠ 0)
    {A B : Matrix I I ℤ}
    (h : (diagonal D)ᵀ * A * diagonal D = (diagonal D)ᵀ * B * diagonal D) :
    A = B := by
  rw [diagonal_transpose] at h
  ext i j
  have e := congrArg (fun M => M i j) h
  simp only [mul_diagonal, diagonal_mul] at e
  exact mul_left_cancel₀ (hnz i) (mul_right_cancel₀ (hnz j) e)

/-- For an integral congruence between two forms up to a prime scalar, we
can choose integral matrices whose reductions have trivial common kernel.
There are no sign, parity, symmetry, or nondegeneracy assumptions on the forms. -/
theorem saturate (X Y U V : Matrix I I ℤ) (hX : X.det ≠ 0)
    (h : Xᵀ * U * X = (p : ℤ) • (Yᵀ * V * Y)) :
    ∃ X' Y' : Matrix I I ℤ, X'.det ≠ 0 ∧ X'ᵀ * U * X' = (p : ℤ) • (Y'ᵀ * V * Y') ∧
      ∀ z : I → ZMod p, (X'.map (Int.castRingHom (ZMod p))) *ᵥ z = 0 →
        (Y'.map (Int.castRingHom (ZMod p))) *ᵥ z = 0 → z = 0 := by
  classical
  let P : ℕ → Prop := fun n => ∃ A B : Matrix I I ℤ, A.det ≠ 0 ∧
    Aᵀ * U * A = (p : ℤ) • (Bᵀ * V * B) ∧ A.det.natAbs = n
  have hP : ∃ n, P n := ⟨_, X, Y, hX, h, rfl⟩
  obtain ⟨A, B, hA, hAB, hmin⟩ := Nat.find_spec hP
  refine ⟨A, B, hA, hAB, ?_⟩
  intro z ha hb
  by_contra hz
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  change z j ≠ 0 at hj
  let t := (z j)⁻¹ • z
  let w : I → ℤ := fun i => ((t i).val : ℤ)
  have hp : p.Prime := Fact.out
  have hw : w j = 1 := by
    have ht : t j = 1 := inv_mul_cancel₀ hj
    let : Fact (1 < p) := ⟨hp.one_lt⟩
    simp only [w, ht, ZMod.val_one, Nat.cast_one]
  have hred : Int.castRingHom (ZMod p) ∘ w = t := by
    funext i
    change (((t i).val : ℤ) : ZMod p) = _
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨A', ha', hdet⟩ := divide_column (p := p) A w j hw (by
    rw [hred, show t = (z j)⁻¹ • z from rfl, mulVec_smul, ha, smul_zero])
  obtain ⟨B', hb', _⟩ := divide_column (p := p) B w j hw (by
    rw [hred, show t = (z j)⁻¹ • z from rfl, mulVec_smul, hb, smul_zero])
  have hA' : A'.det ≠ 0 := by
    intro hn
    exact hA (by rw [← hdet, hn, mul_zero])
  have hAB' : A'ᵀ * U * A' = (p : ℤ) • (B'ᵀ * V * B') := by
    apply cancel_diagonal (fun i => if i = j then (p : ℤ) else 1)
    · intro i
      split
      · exact Int.natCast_ne_zero.mpr hp.ne_zero
      · exact one_ne_zero
    · rw [Matrix.mul_smul, Matrix.smul_mul, ← change_columns, ← change_columns,
        ha', hb', change_columns, change_columns, hAB, Matrix.mul_smul, Matrix.smul_mul]
  have hle : A.det.natAbs ≤ A'.det.natAbs :=
    hmin.le.trans (Nat.find_min' hP ⟨A', B', hA', hAB', rfl⟩)
  rw [← hdet, Int.natAbs_mul, Int.natAbs_natCast] at hle
  exact (lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hA') hp.one_lt).not_ge hle

end MooreArithmetic
