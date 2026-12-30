module

public import MooreWeights
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Regular graphs at the diameter-two spectral threshold

The spectral hypothesis is exactly the upper bound on adjacency
eigenvalues on the orthogonal complement of the constants.
-/

@[expose] public section
namespace MooreGap
noncomputable section
open Matrix Finset SimpleGraph

variable {V : Type} [Fintype V]

variable [Nonempty V] {A : Matrix V V ℝ} {k l x : ℝ}

/-- The bound on the orthogonal complement of the all-ones vector. -/
def SecondAtMost (A : Matrix V V ℝ) (l : ℝ) :=
  ∀ (v : V → ℝ) (x : ℝ), v ≠ 0 → ∑ i, v i = 0 → A *ᵥ v = x • v → x ≤ l

theorem max_row {v : V → ℝ} (hv : v ≠ 0) (he : A *ᵥ v = x • v) :
    ∃ i, x ≤ ∑ j, |A i j| := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => |v j|) univ_nonempty
  have hp : 0 < |v i| := by
    by_contra! h
    apply hv
    funext j
    exact abs_nonpos_iff.mp ((hi j (mem_univ j)).trans h)
  refine ⟨i,le_of_mul_le_mul_right ?_ hp⟩
  calc
    x * |v i| ≤ |x| * |v i| := mul_le_mul_of_nonneg_right (le_abs_self _) hp.le
    _ = |(A *ᵥ v) i| := by rw [he,Pi.smul_apply,smul_eq_mul,abs_mul]
    _ ≤ ∑ j, |A i j * v j| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      rw [sum_mul]
      exact sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hi j (mem_univ j)) (abs_nonneg _)

variable [DecidableEq V]

theorem shift_cutoff (ha : Regular A k) (h : SecondAtMost A l) (j : V) :
    (shift_symm ha l).eigenvalues j ≤ l := by
  let H := shift_symm ha l
  have ev : shift A k l *ᵥ vec H j = H.eigenvalues j • vec H j := H.mulVec_eigenvectorBasis j
  obtain ⟨e,f⟩ := principal ha ev
  rcases mul_eq_mul_right_iff.mp f with he | he
  · exact he.le
  · exact h _ _ (vec_ne_zero H j) he (by simpa [he,show (fun _ : V => (0:ℝ)) = 0 from rfl] using e)

theorem extreme (ha : Regular A k) (hl : 0 < l) (hq : q k l = 0)
    (hk : 2 ≤ k) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ j, -t ≤ (shift_symm ha l).eigenvalues j) ∧
      (0 ≤ q k (-t) → ∃ i, q k (-t) ≤ ∑ j, |defect A k i j|) := by
  let H := shift_symm ha l
  obtain ⟨a,_,ha'⟩ := exists_min_image univ H.eigenvalues univ_nonempty
  let t := max 0 (-H.eigenvalues a)
  refine ⟨t,le_max_left _ _,fun j => ?_,?_⟩
  · exact le_trans (neg_le.mp (show -H.eigenvalues a ≤ t from le_max_right _ _))
      (ha' j (mem_univ _))
  · intro hp
    have hneg : H.eigenvalues a < 0 := by
      by_contra! h
      have ht : t = 0 := max_eq_left (by linarith)
      rw [ht,q] at hp
      linarith
    have ev : shift A k l *ᵥ vec H a = H.eigenvalues a • vec H a := H.mulVec_eigenvectorBasis a
    have hzero := (mul_eq_mul_right_iff.mp (principal ha ev).2).resolve_left (by linarith)
    have ht : -t = H.eigenvalues a := by unfold t; rw [max_eq_right (by linarith),neg_neg]
    rw [ht]
    apply max_row (vec_ne_zero H a)
    simpa [hzero,show (fun _ : V => (0:ℝ)) = 0 from rfl] using defect_vec ha hq ev

variable (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

theorem dichotomy (hg : G.IsRegularOfDegree d) (hk : 2 ≤ d)
    (hl : 0 < l) (hq : q d l = 0) (hs : SecondAtMost (G.adjMatrix ℝ) l) :
    (Fintype.card V = d^2+1 ∧ defect (G.adjMatrix ℝ) d = 0) ∨
      4*(Fintype.card V : ℝ) < (d+l+1)*(3*d-l+1) := by
  let F := defect (G.adjMatrix ℝ) d
  let r := (d:ℝ)^2+1-(Fintype.card V : ℝ)
  let n := (Fintype.card V : ℝ)
  have hn : 0 < n := by unfold n; positivity
  have hk' : 2 ≤ (d:ℝ) := by exact_mod_cast hk
  have hr (i : V) : (∑ j, F i j) = r := (regular_defect (reg_graph G hg)).2 i
  let i := Classical.arbitrary V
  by_cases e : F = 0
  · left
    have h := hr i
    simp only [e,Matrix.zero_apply,sum_const_zero,r] at h
    have h' : (Fintype.card V : ℝ) = (d:ℝ)^2+1 := by linarith
    exact ⟨by exact_mod_cast h',e⟩
  right
  obtain ⟨t,ht,he,htop⟩ := extreme (reg_graph G hg) hl hq hk'
  let c := r / n
  let b := (d+l+1)*c
  have hw (i : V) : r + ∑ j, |F i j| ≤ (d+t)*b ∧
      (0 < c → 0 ≤ q d (-t) → r + ∑ j, |F i j| < (d+t)*b) :=
    row_bound G hg hq (by linarith) (shift_cutoff (reg_graph G hg) hs) he i
  have htabs (i : V) : |r| ≤ ∑ j, |F i j| := by
    rw [← hr i]
    exact abs_sum_le_sum_abs _ _
  have hdt : 0 < (d:ℝ)+t := by linarith
  have hdl : 0 < (d:ℝ)+l+1 := by linarith
  have hp : 0 < r := by
    by_contra! h
    have hzero : r = 0 := by
      by_contra hz
      have hb : b < 0 := mul_neg_of_pos_of_neg hdl (div_neg_of_neg_of_pos
        (lt_of_le_of_ne h hz) hn)
      linarith only [mul_neg_of_pos_of_neg hdt hb,(hw i).1,htabs i,neg_le_abs r]
    apply e
    ext u v
    have f := (hw u).1
    unfold b c at f
    simp [hzero] at f
    have g := single_le_sum (f := fun a => |F u a|) (fun a _ => abs_nonneg (F u a))
      (mem_univ v)
    exact abs_nonpos_iff.mp (g.trans f)
  have hc : 0 < c := div_pos hp hn
  have eb : n*b = (d+l+1)*r := by unfold b c; field_simp
  refine family_gap (t := t) hk' hl hq rfl hp eb (mul_nonneg hdl.le hc.le) ?_ ?_
  · linarith only [(hw i).1,htabs i,le_abs_self r]
  · intro h
    obtain ⟨u,hu⟩ := htop h
    exact lt_of_le_of_lt (add_le_add (le_refl r) hu) ((hw u).2 hc h)

def limit (d : ℕ) := (Real.sqrt (4*d-3)-1)/2

theorem limit_eq (hk : 2 ≤ d) : 0 < limit d ∧ q d (limit d) = 0 := by
  have hd : 2 ≤ (d:ℝ) := by exact_mod_cast hk
  have hs := Real.sq_sqrt (show 0 ≤ 4*(d:ℝ)-3 by linarith)
  unfold limit q
  constructor
  · nlinarith [Real.sqrt_nonneg (4*(d:ℝ)-3)]
  · linarith

/-- At the threshold in Problem 5.4 one has either the Moore case
or a strict gap below the indicated order. -/
theorem moore_gap (hg : G.IsRegularOfDegree d) (hk : 2 ≤ d)
    (hs : SecondAtMost (G.adjMatrix ℝ) (limit d)) :
    (Fintype.card V = d^2+1 ∧
      ∀ i j : V, i ≠ j → (G.adjMatrix ℕ * G.adjMatrix ℕ) i j + G.adjMatrix ℕ i j = 1) ∨
    (Fintype.card V : ℝ) < (d+limit d+1)*(3*d-limit d+1)/4 := by
  obtain ⟨hl,hq⟩ := limit_eq hk
  rcases dichotomy G hg hk hl hq hs with ⟨h,e⟩ | h
  · left
    refine ⟨h,fun i j hij => ?_⟩
    have he := congrArg (fun M : Matrix V V ℝ => M i j) e
    simp only [defect,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.zero_apply,
      Matrix.one_apply_ne hij,J,of_apply,smul_eq_mul,mul_zero,sub_zero] at he
    have h' := sub_eq_zero.mp he
    simp [Matrix.mul_apply,adjMatrix_apply] at h'
    have : ((↑((G.adjMatrix ℕ * G.adjMatrix ℕ) i j + G.adjMatrix ℕ i j)):ℝ) = 1 := by
      simpa [Matrix.mul_apply,adjMatrix_apply] using h'
    exact_mod_cast this
  · right
    linarith

theorem degree_57 (hg : G.IsRegularOfDegree 57)
    (hs : SecondAtMost (G.adjMatrix ℝ) 7) :
    Fintype.card V = 3250 ∨ Fintype.card V ≤ 2680 := by
  rcases dichotomy G hg (by decide) (by norm_num : (0:ℝ) < 7)
    (by norm_num [q]) hs with ⟨h,_⟩ | h
  · left
    exact h
  · norm_num at h
    by_contra! he
    have hd := G.sum_degrees_eq_twice_card_edges
    have eq : ∑ v, G.degree v = ∑ _v : V, 57 := sum_congr rfl (fun v _ => hg v)
    rw [eq,sum_const,card_univ,smul_eq_mul] at hd
    have hp : 2682 ≤ Fintype.card V := by omega
    have h' : (2682 : ℝ) ≤ Fintype.card V := by exact_mod_cast hp
    linarith

end
end MooreGap
