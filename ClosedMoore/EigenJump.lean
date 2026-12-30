module

public import SecondOrdered
public import SharpSpectrum

/-!
# The exact second eigenvalue above twice the two-step count
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Matrix Finset SimpleGraph MooreGap


variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {s : ℝ}
variable (h : Setup G d s) (hd : 17 ≤ d)
variable (h1 : ∀ i, twins G i = {i})
include h hd h1

theorem square_column (i a : V) :
    (G.adjMatrix ℝ * G.adjMatrix ℝ) a i =
      (if a ∈ oddSet G i then 0 else 1) + ((d:ℝ)-1) * (Pi.single i 1 : V → ℝ) a := by
  rw [adj_common]
  by_cases e : a = i
  · subst a
    have ho := twin_out (self_twin h i)
    simp [common,ho,h.reg i]
  rw [Pi.single_eq_of_ne e,mul_zero,add_zero]
  have ce : common G a i = common G i a := inter_comm _ _
  rw [ce]
  split
  next he =>
    have hne : R G i a ≠ 1 := fun z => shell_even h (Or.inr hd) ((mem_shell i a).mpr z) he
    have hu := no_square h i a
    simp only [R,ite_eq_right (Ne.symm e)] at hu hne
    rw [show (common G i a).card = 0 by omega,Nat.cast_zero]
  next he =>
    rw [common_or_class h (Ne.symm e) he,h1]
    simp [e]

theorem singleton_lower {b : ℝ} (hs : SecondAtMost (G.adjMatrix ℝ) b) :
    Real.sqrt ((d:ℝ)-1) ≤ b := by
  let r := Real.sqrt ((d:ℝ)-1)
  have hd' : (17:ℝ) ≤ d := by exact_mod_cast hd
  have hr : r^2 = (d:ℝ)-1 := Real.sq_sqrt (by linarith)
  have hp : 0 < r := Real.sqrt_pos.mpr (by linarith)
  let i := Classical.arbitrary V
  have hc : 0 < (shell G i).card := by nlinarith [shell_size h i]
  obtain ⟨j,hj⟩ := card_pos.mp hc
  have hji : i ≠ j := fun e => self_out i (e.symm ▸ hj)
  have hne : ¬ G.Adj i j := fun e => by
    have := (mem_shell i j).mp hj
    rw [edge_zero h e] at this
    contradiction
  have ho := same_odd h (Or.inr hd) (shell_even h (Or.inr hd) hj)
  let z := u G r i - u G r j
  have hz : z ≠ 0 := by
    intro e
    have eq := congrFun (sub_eq_zero.mp e : u G r i = u G r j) i
    simp [u,adjMatrix_apply,hji,hne] at eq
    exact hp.ne' eq
  have ht : ∑ a, z a = 0 := by
    simp only [z,Pi.sub_apply,sum_sub_distrib,u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      sum_add_distrib,reg_sum (reg_graph G h.reg),← mul_sum]
    simp
  apply hs _ r hz ht
  simp only [z,u,mulVec_sub,mulVec_add,mulVec_smul,mulVec_mulVec]
  ext a
  simp only [mulVec_single_one,col,transpose_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    square_column h hd h1,ho,← hr]
  ring

theorem singleton_upper : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt ((d:ℝ)-1)) := by
  intro v t hv hz he
  by_contra! ht
  have hu := h.upper _ _ hv hz he
  have hd' : (17:ℝ) ≤ d := by exact_mod_cast hd
  have ht' : 0 < t := lt_of_le_of_lt (Real.sqrt_nonneg _) ht
  have e : t^2 - d + 1 ≠ 0 := by
    have hs := Real.sqrt_nonneg ((d:ℝ)-1)
    nlinarith [Real.sq_sqrt (show 0 ≤ (d:ℝ)-1 by linarith)]
  have hm (i : V) : (t^2-d+1)*v i = ∑ j ∈ (oddSet G i)ᶜ, v j := by
    rw [← summed_step h (Or.inr hd) he i,h1,sum_singleton,add_mul,one_mul]
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hf
    exact hv (funext hf)
  have hx (j : V) (hj : j ∈ shell G i) : v j = v i := by
    have hj' := hm j
    rw [same_odd h (Or.inr hd) (shell_even h (Or.inr hd) hj),← hm i] at hj'
    exact mul_left_cancel₀ e hj'
  have ha := second_step h he i
  rw [sum_congr rfl hx,sum_const,nsmul_eq_mul] at ha
  have hb := mul_right_cancel₀ hi ha
  have hh : ((shell G i).card:ℝ)+d=(d:ℝ)^2 := by exact_mod_cast shell_size h i
  nlinarith [h.root]

omit h hd h1 in
/-- Above twice the two-step count the order determines the second eigenvalue. -/
theorem eigen_jump (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hd : 17 ≤ d) (hg : G.IsRegularOfDegree d)
    (hn : 1 < Fintype.card V) (hl : 2*(d*(d-1)) < Fintype.card V)
    (hs : (adjHermitian G).eigenvalues₀ ⟨1,hn⟩ ≤ Real.sqrt d) :
    (adjHermitian G).eigenvalues₀ ⟨1,hn⟩ =
      if Fintype.card V = 2*(d*(d-1)+1) then Real.sqrt ((d:ℝ)-1) else Real.sqrt d := by
  have he : 2*(d:ℝ)*((d:ℝ)-1) < Fintype.card V := by
    rw [mul_assoc,← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ d)]
    exact_mod_cast hl
  have hp : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
  have eq := fun {b : ℝ} => second_iff_sorted (b := b) (reg_graph G hg) (adjHermitian G)
      hn (upper_regular G hg)
  have h : Setup G d (Real.sqrt d) := ⟨hg,eq.mpr hs,he,by omega,Real.sq_sqrt (by positivity),hp⟩
  have hm := eq.mpr (le_refl ((adjHermitian G).eigenvalues₀ ⟨1,hn⟩))
  obtain ⟨a,ha,_,_,hv,ht⟩ := defect h (Or.inr hd) (Classical.arbitrary V)
  split
  next hv' =>
    have hh (i : V) : twins G i = {i} := by
      have hc : (twins G i).card ≤ 1 := by have := ht i; omega
      exact eq_singleton_iff_unique_mem.mpr ⟨self_twin h i,fun _ hi =>
        card_le_one.mp hc _ hi _ (self_twin h i)⟩
    exact le_antisymm (eq.mp (singleton_upper h hd hh)) (singleton_lower h hd hh hm)
  next hv' =>
    refine le_antisymm hs (not_lt.mp fun hlt => ?_)
    let i := Classical.arbitrary V
    have hc : (twins G i).card ≤ 1 := card_le_one.mpr
      fun _ hj _ hk => twin_unique h hj hk hlt hm
    have := ht i
    omega

omit h hd h1 in
/-- Immediately below the projective-plane value, even order 2K+1 is impossible. -/
theorem below_projective (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hd : 17 ≤ d) (hg : G.IsRegularOfDegree d) (hn : 1 < Fintype.card V)
    (hs : (adjHermitian G).eigenvalues₀ ⟨1,hn⟩ < Real.sqrt ((d:ℝ)-1)) :
    Fintype.card V ≤ 2*(d*(d-1)) := by
  have hu : Real.sqrt ((d:ℝ)-1) ≤ Real.sqrt d := Real.sqrt_le_sqrt (by linarith)
  by_contra! hl
  rw [eigen_jump G d hd hg hn hl (hs.le.trans hu)] at hs
  split at hs <;> linarith

omit h hd h1 [Nonempty V] in
theorem thirty_exact (G : SimpleGraph V) [DecidableRel G.Adj] (hg : G.IsRegularOfDegree 30)
    (hn : 1 < Fintype.card V) (hl : 1740 < Fintype.card V)
    (hs : (adjHermitian G).eigenvalues₀ ⟨1,hn⟩ ≤ Real.sqrt 30) :
    Fintype.card V = 1742 ∧ (adjHermitian G).eigenvalues₀ ⟨1,hn⟩ = Real.sqrt 29 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hg' := (second_iff_sorted (reg_graph G hg) (adjHermitian G)
      hn (upper_regular G hg)).mpr hs
  have hu := order_thirty G hg hg'
  have h' : Setup G 30 (Real.sqrt 30) := by
    refine ⟨hg,hg',?_,by decide,?_,by positivity⟩
    · have he : (1740:ℝ) < Fintype.card V := by exact_mod_cast hl
      norm_num
      linarith
    · norm_num
  have hv := side_size h' (Or.inr (by decide)) (Classical.arbitrary V)
  have he : Fintype.card V = 1742 := by omega
  refine ⟨he,?_⟩
  have e := eigen_jump G 30 (by decide) hg hn hl (by norm_num; exact hs)
  rw [ite_eq_left_iff.mpr (fun hne => False.elim (hne he))] at e
  norm_num at e
  exact e

end
end SharpMoore
