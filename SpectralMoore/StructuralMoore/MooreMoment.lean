module

public import MooreMatrix

/-!
# Diagonal moments with the principal eigenvalue shifted to the cutoff
-/

@[expose] public section
namespace MooreGap
noncomputable section
open Matrix Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

variable {A : Matrix V V ℝ} {k l x : ℝ} {v : V → ℝ}

def vec {S : Matrix V V ℝ} (hS : S.IsHermitian) (j : V) : V → ℝ :=
  ⇑(hS.eigenvectorBasis j)

theorem resolution {S : Matrix V V ℝ} (hS : S.IsHermitian)
    (M : Matrix V V ℝ) (i : V) :
    ∑ j, (M *ᵥ vec hS j) i * vec hS j i = M i i := by
  let U : Matrix V V ℝ := hS.eigenvectorUnitary
  have hu : U * star U = 1 := Unitary.coe_mul_star_self hS.eigenvectorUnitary
  calc
    _ = (M * U * star U) i i := by
      rw [Matrix.mul_apply]
      apply sum_congr rfl
      intro j _
      simp only [Matrix.mul_apply,star_apply,star_trivial,U,
        hS.eigenvectorUnitary_apply,vec,mulVec,dotProduct]
    _ = M i i := by rw [mul_assoc,hu,mul_one]

theorem moment {S : Matrix V V ℝ} (hS : S.IsHermitian) (M : Matrix V V ℝ)
    (p : ℝ → ℝ) (a : ℝ) (i : V)
    (h : ∀ j, M *ᵥ vec hS j =
      (p (hS.eigenvalues j)) • vec hS j + (fun _ => a * ∑ u, vec hS j u)) :
    ∑ j, p (hS.eigenvalues j) * (vec hS j i)^2 = M i i - a := by
  have e := resolution hS (M - a • J V) i
  simp only [sub_mulVec,smul_mulVec,ones_mul,h,Matrix.sub_apply,Matrix.smul_apply] at e
  simp [Pi.smul_apply,J, mul_assoc,sq] at e ⊢
  exact e

omit [DecidableEq V] in
theorem principal [Nonempty V] (ha : Regular A k)
    (hv : shift A k l *ᵥ v = x • v) :
    A *ᵥ v = x • v + (fun _ => ((k-l) / Fintype.card V) * ∑ i, v i) ∧
    x * (∑ i, v i) = l * ∑ i, v i := by
  unfold shift at hv
  rw [sub_mulVec,smul_mulVec,ones_mul,sub_eq_iff_eq_add] at hv
  refine ⟨hv,?_⟩
  have e := reg_sum ha v
  rw [hv] at e
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,
    sum_const,card_univ,nsmul_eq_mul] at e
  have hne : (Fintype.card V : ℝ) ≠ 0 := by positivity
  field_simp at e
  linarith

variable [Nonempty V]

theorem defect_vec (ha : Regular A k) (hl : q k l = 0)
    (hv : shift A k l *ᵥ v = x • v) :
    defect A k *ᵥ v =
      q k x • v + (fun _ => ((k^2+1-Fintype.card V) / Fintype.card V) * ∑ i, v i) := by
  obtain ⟨h,hx⟩ := principal ha hv
  rw [defect,sub_mulVec,sub_mulVec,add_mulVec,← mulVec_mulVec,h,mulVec_add,
    mulVec_smul,h,reg_const ha,smul_mulVec,one_mulVec,ones_mul]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hxl : x = l
  · subst x
    have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
    unfold q at *
    field_simp
    linear_combination - (∑ i, v i) * hl
  · have he := (mul_eq_mul_right_iff.mp hx).resolve_left hxl
    rw [he]
    unfold q
    ring

theorem next_vec (ha : Regular A k) (hl : q k l = 0)
    (hv : shift A k l *ᵥ v = x • v)
    {M : Matrix V V ℝ} {u c a : ℝ} (hm : Regular M u)
    (he : M *ᵥ v = c • v + (fun _ => a * ∑ i, v i)) :
    (M * defect A k) *ᵥ v =
      (c*q k x) • v + (fun _ => (u*((k^2+1-Fintype.card V) / Fintype.card V)) * ∑ i, v i) := by
  obtain ⟨_,hx⟩ := principal ha hv
  rw [← mulVec_mulVec,defect_vec ha hl hv,mulVec_add,mulVec_smul,he,reg_const hm]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases hxl : x = l
  · subst x
    rw [hl]
    ring
  · have hz := (mul_eq_mul_right_iff.mp hx).resolve_left hxl
    rw [hz]
    ring

omit [Nonempty V] in
theorem vec_ne_zero {S : Matrix V V ℝ} (hS : S.IsHermitian) (j : V) :
    vec hS j ≠ 0 := by
  intro e
  have h := hS.star_eigenvectorUnitary_mulVec j
  change _ *ᵥ vec hS j = _ at h
  rw [e,mulVec_zero] at h
  have h' := congrFun h j
  simp at h'

end
end MooreGap
