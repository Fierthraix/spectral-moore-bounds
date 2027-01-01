module

public import GeneralBlock
public import GeneralQuotientStack

/-!
# Completing a divisible semiplane by the complementary quotient design

The equality case of Dembowski, Finite Geometries, §7.4, Theorem 13(c).
Use integer Gram identities so that no matrix rank computation is needed.
-/

@[expose] public section
noncomputable section
namespace MooreGeometry

open Matrix Finset SharpMoore SharpMoore.General

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
  {k a : ℕ}

/-- An incidence matrix with its original class labels and ordinary row totals. -/
structure Labeled (I A : Type) [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (k a : ℕ) extends Incidence I A k a where
  s : I → A
  t : I → A
  hs : S = slots s
  ht : T = slots t
  surj_s : Function.Surjective s
  surj_t : Function.Surjective t
  size_s : ∀ j, (univ.filter (fun i => s i = j)).card = a
  size_t : ∀ j, (univ.filter (fun i => t i = j)).card = a
  row : ∀ i, ∑ j, N i j = k
  col : ∀ j, ∑ i, N i j = k

namespace Labeled
variable (D : Labeled I A k a)

def flip : Labeled I A k a :=
  ⟨D.toIncidence.swap,D.t,D.s,D.ht,D.hs,D.surj_t,D.surj_s,D.size_t,D.size_s,D.col,D.row⟩

/-- Add a point for each line class and a line for each point class. -/
def completed : Matrix (I ⊕ A) (I ⊕ A) ℤ :=
  fromBlocks D.N D.Tᵀ D.S (unity A A - D.Qᵀ)

private theorem transpose_completed : D.completedᵀ = D.flip.completed := by
  unfold completed flip
  rw [fromBlocks_transpose,transpose_sub,transpose_transpose,transpose_transpose]
  simp only [Incidence.swap_quotient, transpose_transpose]
  rfl

private theorem quotient_col (j : A) : ∑ i, D.Q i j = k := by
  obtain ⟨w,rfl⟩ := D.surj_s j
  have h := congrArg (fun M : Matrix A I ℤ => ∑ i, M i w) D.align₂
  have hleft : (∑ i, (D.T * D.N) i w) = k := by
    rw [D.ht]
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← sum_mul, slots, of_apply]
    simp [D.col]
  have hright : (∑ i, (D.Q * D.S) i w) = ∑ i, D.Q i (D.s w) := by
    rw [D.hs]
    simp [Matrix.mul_apply,slots]
  exact hright.symm.trans (h.symm.trans hleft)

theorem completed_row (hb : Fintype.card A + a = 2 * k + 1) (i : I ⊕ A) :
    ∑ j, D.completed i j = (k : ℤ) + 1 := by
  rw [Fintype.sum_sum_type]
  cases i with
  | inl i =>
    simp only [completed, fromBlocks_apply₁₁, fromBlocks_apply₁₂, D.row, D.ht]
    simp [slots]
  | inr i =>
    simp only [completed, fromBlocks_apply₂₁, fromBlocks_apply₂₂, D.hs,
      Matrix.sub_apply, transpose_apply, sum_sub_distrib, D.quotient_col]
    have hsi : ∑ j, slots D.s i j = (a : ℤ) := by simp [slots,D.size_s]
    rw [hsi]
    simp only [unity, of_apply, sum_const, card_univ, nsmul_eq_mul, mul_one]
    omega

private theorem upperLeft : D.N * D.Nᵀ + D.Tᵀ * D.T = (k : ℤ) • (1 : Matrix I I ℤ) +
    unity I I := by
  rw [D.dual, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, D.ht, slots_total]
  abel

private theorem upperRight : D.N * D.Sᵀ + D.Tᵀ * (unity A A - D.Q) = unity I A := by
  rw [D.align₁, Matrix.mul_sub, add_comm, sub_add_cancel, D.ht]
  ext i j
  simp [slots,unity,Matrix.mul_apply]

private theorem lowerLeft : D.S * D.Nᵀ + (unity A A - D.Qᵀ) * D.T = unity A I := by
  have h := congrArg Matrix.transpose D.upperRight
  rw [transpose_add, transpose_mul, transpose_mul, transpose_sub,
    transpose_transpose, transpose_transpose] at h
  exact h

private theorem lowerRight (hb : Fintype.card A + a = 2 * k + 1) :
    D.S * D.Sᵀ + (unity A A - D.Qᵀ) * (unity A A - D.Q) =
      (k : ℤ) • (1 : Matrix A A ℤ) + unity A A := by
  have e1 : unity A A * D.Q = (k : ℤ) • unity A A := by
    ext i j
    simp [Matrix.mul_apply,unity,D.quotient_col]
  have e2 : D.Qᵀ * unity A A = (k : ℤ) • unity A A := by
    ext i j
    simp [Matrix.mul_apply,unity,D.quotient_col]
  have e3 : unity A A * unity A A = (Fintype.card A : ℤ) • unity A A := by
    ext i j
    simp [Matrix.mul_apply,unity]
  rw [D.rows, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, e1, e2, e3, D.quotient_gram]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,unity,of_apply]
  have he : (Fintype.card A : ℤ) + a = 2 * (k : ℤ) + 1 := by exact_mod_cast hb
  linarith

theorem completed_gram (hb : Fintype.card A + a = 2 * k + 1) :
    D.completed * D.completedᵀ = (k : ℤ) • (1 : Matrix (I ⊕ A) (I ⊕ A) ℤ) +
      unity (I ⊕ A) (I ⊕ A) := by
  have hJ : (unity A A)ᵀ = unity A A := rfl
  rw [completed, fromBlocks_transpose, transpose_sub, hJ, transpose_transpose,
    transpose_transpose, fromBlocks_multiply, D.upperLeft, D.upperRight, D.lowerLeft,
    D.lowerRight hb]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,unity,of_apply] <;> simp

theorem completed_dual (hb : Fintype.card A + a = 2 * k + 1) :
    D.completedᵀ * D.completed = (k : ℤ) • (1 : Matrix (I ⊕ A) (I ⊕ A) ℤ) +
      unity (I ⊕ A) (I ⊕ A) := by
  have h := D.flip.completed_gram hb
  rw [← D.transpose_completed,transpose_transpose] at h
  exact h

/-- The Gram diagonal and the integer row sum force every entry to be a bit. -/
theorem completed_bit (hb : Fintype.card A + a = 2 * k + 1) (i j : I ⊕ A) :
    D.completed i j = 0 ∨ D.completed i j = 1 := by
  have hdiag : ∑ t, D.completed i t * D.completed i t = (k : ℤ) + 1 := by
    have h := congrArg (fun M => M i i) (D.completed_gram hb)
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, ite_true, smul_eq_mul, mul_one, unity, of_apply] using h
  have hzero : ∑ t, (D.completed i t * D.completed i t - D.completed i t) = 0 := by
    rw [sum_sub_distrib,hdiag,D.completed_row hb,sub_self]
  have hnonneg (z : ℤ) : 0 ≤ z * z - z := by
    by_cases hz : z ≤ 0
    · exact sub_nonneg.mpr (hz.trans (mul_self_nonneg _))
    · have : 1 ≤ z := by omega
      nlinarith
  have hz := (sum_eq_zero_iff_of_nonneg (fun t _ => hnonneg (D.completed i t))).mp
    hzero j (mem_univ _)
  rw [← mul_one (D.completed i j)] at hz
  have he : D.completed i j * (D.completed i j - 1) = 0 := by
    simpa [mul_sub] using hz
  exact (mul_eq_zero.mp he).imp_right sub_eq_zero.mp

end Labeled
end MooreGeometry
end
