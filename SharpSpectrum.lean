module

public import SharpCompletion

/-!
# The possible eigenvalues of every near-extremal graph
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {s : ℝ}
variable (h : Setup G d s)
include h


theorem second_step {t : ℝ} {v : V → ℝ} (he : G.adjMatrix ℝ *ᵥ v = t • v) (i : V) :
    (t^2-d)*v i = ∑ j ∈ shell G i, v j := by
  let A := G.adjMatrix ℝ
  have e : ∀ j, (A*A) i j = (if R G i j = 1 then 1 else 0) + (if j=i then (d:ℝ) else 0) := by
    intro j
    unfold A
    rw [adj_common]
    by_cases hj : i = j
    · subst j
      simp [common,R,h.reg i]
    · have hr : (common G i j).card ≤ 1 := by simpa [R,hj] using no_square h i j
      simp only [R,ite_eq_right hj,ite_eq_right (Ne.symm hj),add_zero]
      split <;> norm_cast; omega
  have hv : (A*A) *ᵥ v = (t^2) • v := by
    rw [← mulVec_mulVec,show A *ᵥ v = t • v from he,mulVec_smul,
      show A *ᵥ v = t • v from he,smul_smul,sq]
  have h' := congrFun hv i
  simp only [Matrix.mulVec,dotProduct,e,add_mul,ite_mul,one_mul,zero_mul,
    sum_add_distrib,Pi.smul_apply,smul_eq_mul] at h'
  rw [shell,sum_filter]
  simp at h'
  linarith

variable (hn : 2*d^2 ≤ Fintype.card V ∨ 17 ≤ d)
include hn

theorem summed_step {t : ℝ} {v : V → ℝ} (he : G.adjMatrix ℝ *ᵥ v = t • v) (i : V) :
    (t^2-d)*v i + ∑ j ∈ twins G i, v j = ∑ j ∈ (oddSet G i)ᶜ, v j := by
  have e : shell G i ∪ twins G i = (oddSet G i)ᶜ := by
    ext j
    simp only [twins,mem_union,mem_compl]
    have : j ∈ shell G i → j ∉ oddSet G i := fun hj => shell_even h hn hj
    tauto
  have hj : Disjoint (shell G i) (twins G i) := disjoint_left.mpr fun _ a b =>
    mem_compl.mp b (mem_union_left _ a)
  rw [second_step h he,← sum_union hj,e]

theorem three_squares {z : ℕ} (hz : ∀ j, (twins G j).card = z)
    {t : ℝ} {v : V → ℝ} (hv : v ≠ 0) (he : G.adjMatrix ℝ *ᵥ v = t • v) :
    t^2 = (d:ℝ)^2 ∨ t^2 = d ∨ t^2 = (d:ℝ)-z := by
  by_cases ht : t^2 = d
  · exact Or.inr (Or.inl ht)
  by_cases hu : t^2 = (d:ℝ)-z
  · exact Or.inr (Or.inr hu)
  left
  have hc (i : V) (j : V) (hj : j ∈ twins G i) : v j = v i := by
    have ha := summed_step h hn he j
    rw [twin_same h hj,same_odd h hn (twin_out hj),← summed_step h hn he i] at ha
    exact mul_left_cancel₀ (sub_ne_zero.mpr ht) (add_right_cancel ha)
  have hm (i : V) : (t^2-d+z)*v i = ∑ j ∈ (oddSet G i)ᶜ, v j := by
    rw [← summed_step h hn he i,sum_congr rfl (hc i),sum_const,nsmul_eq_mul,hz,add_mul]
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! e
    exact hv (funext e)
  have hx (j : V) (hj : j ∈ shell G i) : v j = v i := by
    have hj' := hm j
    rw [same_odd h hn (shell_even h hn hj),← hm i] at hj'
    exact mul_left_cancel₀ (by intro w; apply hu; linarith : t^2-d+z ≠ 0) hj'
  have ha := second_step h he i
  rw [sum_congr rfl hx,sum_const,nsmul_eq_mul] at ha
  have hb := mul_right_cancel₀ hi ha
  have hs : ((shell G i).card:ℝ)+d=(d:ℝ)^2 := by exact_mod_cast shell_size h i
  linarith

omit h hn [DecidableEq V] in
theorem near_spectrum (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hd : 17 ≤ d) (hg : G.IsRegularOfDegree d)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt d))
    (hn : 2*(d*(d-1)) < Fintype.card V) :
    ∃ z : ℕ, 1 ≤ z ∧ z ≤ d ∧ z ∣ d*(d-1) ∧ Fintype.card V = 2*(d*(d-1)+z) ∧
      ∀ (t : ℝ) (v : V → ℝ), v ≠ 0 → G.adjMatrix ℝ *ᵥ v = t • v →
        t^2 = (d:ℝ)^2 ∨ t^2 = d ∨ t^2 = (d:ℝ)-z := by
  classical
  have he : 2*(d:ℝ)*((d:ℝ)-1) < Fintype.card V := by
    rw [mul_assoc,← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ d)]
    exact_mod_cast hn
  have hp : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
  have h : Setup G d (Real.sqrt d) := ⟨hg,hs,he,by omega,Real.sq_sqrt (by positivity),hp⟩
  obtain ⟨z,hz,hzd,hdiv,heq,hc⟩ := defect h (Or.inr hd) (Classical.arbitrary V)
  exact ⟨z,hz,hzd,hdiv,heq,fun _ _ hv he => three_squares h (Or.inr hd) hc hv he⟩

end
end SharpMoore
