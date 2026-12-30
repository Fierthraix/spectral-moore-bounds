module

public import MooreMoment

/-!
# Local row inequalities from the spectral moments
-/

@[expose] public section
namespace MooreGap
noncomputable section
open Matrix Finset SimpleGraph

variable {V : Type} [Fintype V]

variable {k l t r n c b z : ℝ}

theorem spectrum_sum (x w : V → ℝ)
    (hl : q k l = 0) (hx : ∀ j, x j ≤ l) (ht : ∀ j, -t ≤ x j)
    (hf : ∑ j, q k (x j) * (w j)^2 = -c)
    (hg : ∑ j, (x j * q k (x j)) * (w j)^2 = b-k*c)
    (hh : ∑ j, (q k (x j) * q k (x j)) * (w j)^2 = z-r*c)
    (hr : r = k^2+1-n) (hc : n*c = r) :
    r+z+(l+t)*b ≤ (k+t)*((k+l+1)*c) ∧
    (0 < c → 0 ≤ q k (-t) → r+z+(l+t)*b < (k+t)*((k+l+1)*c)) := by
  let term := fun j => -(x j+t)*(x j+l+1)*q k (x j) * (w j)^2
  have hpos (j : V) : 0 ≤ term j := by
    have h := mul_nonneg (show 0 ≤ x j+t by linarith [ht j]) (sign hl (hx j))
    unfold term
    apply mul_nonneg _ (sq_nonneg _)
    linarith only [h]
  have he : ∑ j, term j = (k+t)*((k+l+1)*c) - (r+z+(l+t)*b) := by
    calc
      _ = ∑ j, (-(q k (x j) * q k (x j) * (w j)^2) -
          (l+t)*(x j * q k (x j) * (w j)^2) -
          (k-1+t*(l+1))*(q k (x j)*(w j)^2)) := by
        apply sum_congr rfl
        intro j _
        unfold term q
        ring
      _ = _ := by
        rw [sum_sub_distrib,sum_sub_distrib,sum_neg_distrib,← mul_sum,← mul_sum,hf,hg,hh]
        linear_combination c*hr - hc
  constructor
  · have := sum_nonneg (s := univ) (fun j _ => hpos j)
    linarith
  intro hp hq
  obtain ⟨j,hj⟩ : ∃ j, q k (x j) * (w j)^2 < 0 := by
    by_contra! h
    have := sum_nonneg (s := univ) (fun j _ => h j)
    linarith
  have hneg : q k (x j) < 0 := by
    by_contra! h
    exact hj.not_ge (mul_nonneg h (sq_nonneg _))
  have hw : 0 < (w j)^2 := by
    by_contra! h
    exact hj.not_ge (mul_nonneg_of_nonpos_of_nonpos hneg.le h)
  have hterm : 0 < term j := mul_pos (strict_sign hl (hx j) (ht j) hq hneg) hw
  have hsum := sum_pos' (s := univ) (fun j _ => hpos j) ⟨j,mem_univ j,hterm⟩
  linarith

variable [DecidableEq V] [Nonempty V] {A : Matrix V V ℝ}

theorem diag_bound (ha : Regular A k) (hl : q k l = 0)
    (hx : ∀ j, (shift_symm ha l).eigenvalues j ≤ l)
    (ht : ∀ j, -t ≤ (shift_symm ha l).eigenvalues j)
    (i : V) (hd : defect A k i i = 0) :
    let r := k^2+1-(Fintype.card V : ℝ)
    let c := r / (Fintype.card V : ℝ)
    let B := r + (defect A k * defect A k) i i + (l+t)*(A * defect A k) i i
    B ≤ (k+t)*((k+l+1)*c) ∧
      (0 < c → 0 ≤ q k (-t) → B < (k+t)*((k+l+1)*c)) := by
  let H := shift_symm ha l
  have ev (j : V) : shift A k l *ᵥ vec H j = H.eigenvalues j • vec H j :=
    H.mulVec_eigenvectorBasis j
  let c := (k^2+1-(Fintype.card V : ℝ)) / (Fintype.card V : ℝ)
  have e := moment H (defect A k) (q k) c i (fun j => defect_vec ha hl (ev j))
  rw [hd,zero_sub] at e
  have f := moment H (A * defect A k) (fun x => x * q k x) (k*c) i
    (fun j => next_vec ha hl (ev j) ha (principal ha (ev j)).1)
  have g := moment H (defect A k * defect A k) (fun x => q k x * q k x)
    ((k^2+1-(Fintype.card V : ℝ))*c) i
    (fun j => next_vec ha hl (ev j) (regular_defect ha) (defect_vec ha hl (ev j)))
  exact spectrum_sum (n := Fintype.card V) H.eigenvalues (fun j => vec H j i) hl hx ht
    e f g rfl (by field_simp)

theorem row_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hg : G.IsRegularOfDegree d) (hl : q d l = 0) (hlt : 0 ≤ l+t)
    (hx : ∀ j, (shift_symm (reg_graph G hg) l).eigenvalues j ≤ l)
    (ht : ∀ j, -t ≤ (shift_symm (reg_graph G hg) l).eigenvalues j)
    (i : V) :
    let r := (d:ℝ)^2+1-(Fintype.card V : ℝ)
    let c := r / (Fintype.card V : ℝ)
    let B := r + ∑ j, |defect (G.adjMatrix ℝ) d i j|
    B ≤ (d+t)*((d+l+1)*c) ∧
      (0 < c → 0 ≤ q d (-t) → B < (d+t)*((d+l+1)*c)) := by
  let F := defect (G.adjMatrix ℝ) d
  have h : (∑ j, |F i j|) ≤ (F * F) i i := by
    rw [Matrix.mul_apply]
    refine sum_le_sum fun j _ => ?_
    have e : F j i = F i j := (regular_defect (reg_graph G hg)).1.apply i j
    rw [e,← sq]
    exact integral_abs G hg i j
  have g := mul_nonneg hlt (edge_nonneg G d i)
  obtain ⟨hu,hu'⟩ := diag_bound (reg_graph G hg) hl hx ht i (defect_diag G hg i)
  unfold F at h
  dsimp only
  constructor
  · linarith only [g,h,hu]
  · intro hp hq
    linarith only [g,h,hu' hp hq]

end
end MooreGap
