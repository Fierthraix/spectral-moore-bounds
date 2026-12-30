module

public import SharpMoore

/-!
# A strict cutoff below the square root of the degree
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {s : ℝ}
variable (h : Setup G d s)
include h


omit [Nonempty V] in
theorem total_u (i : V) : ∑ j, u G s i j = (d:ℝ)+s := by
  simp only [u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,
    reg_sum (reg_graph G h.reg),← mul_sum]
  simp

theorem twin_unique {x i j : V} (hi : i ∈ twins G x) (hj : j ∈ twins G x)
    {b : ℝ} (hb : b < s) (hs : SecondAtMost (G.adjMatrix ℝ) b) : i = j := by
  let z := u G s i - u G s j
  have hm : form G d s *ᵥ z = 0 := by
    unfold z
    rw [mulVec_sub,twin_eq h hi,twin_eq h hj,sub_self]
  have ht : ∑ a, z a = 0 := by
    simp only [z, Pi.sub_apply,sum_sub_distrib,total_u h,sub_self]
  have hz : G.adjMatrix ℝ *ᵥ z = s • z := by
    rw [form,shift,sub_mulVec,sub_mulVec,smul_mulVec,one_mulVec,smul_mulVec,ones_mul,ht]
      at hm
    simpa [show (fun _ : V => (0:ℝ)) = 0 from rfl] using (sub_eq_zero.mp hm).symm
  have he : z = 0 := by
    by_contra e
    exact hb.not_ge (hs _ _ e ht hz)
  by_contra hij
  have hne : ¬ G.Adj i j := twin_free h hi hj
  have eq := congrFun (sub_eq_zero.mp he : u G s i = u G s j) i
  simp [u,adjMatrix_apply,hij,hne] at eq
  exact h.pos.ne' eq

theorem below {b : ℝ} (hb : b < s) (hs : SecondAtMost (G.adjMatrix ℝ) b)
    (hd : 17 ≤ d) :
    Fintype.card V + 2*d ≤ 2*d^2+2 := by
  let x := Classical.arbitrary V
  have h1 := odd_count h (Or.inr hd) x
  have h2 : (twins G x).card ≤ 1 :=
    card_le_one.mpr (fun _ hi _ hj => twin_unique h hi hj hb hs)
  have h3 := shell_size h x
  have h4 : Fintype.card V ≤
      (twins G x).card + ((shell G x).card + (oddSet G x).card) := by
    rw [← card_compl_add_card (shell G x ∪ oddSet G x)]
    exact Nat.add_le_add_left (card_union_le _ _) _
  omega

omit h [DecidableEq V] in
theorem below_order (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) {b : ℝ}
    (hd : 17 ≤ d) (hg : G.IsRegularOfDegree d)
    (hb : b < Real.sqrt d) (hs : SecondAtMost (G.adjMatrix ℝ) b) :
    Fintype.card V + 2*d ≤ 2*d^2+2 := by
  classical
  by_contra! hn
  have he : 2*(d:ℝ)*((d:ℝ)-1) < Fintype.card V := by
    have hh : 2*(d:ℝ)^2+2 < Fintype.card V + 2*d := by exact_mod_cast hn
    linarith
  have hu : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt d) :=
    fun v x hv hx e => (hs v x hv hx e).trans hb.le
  have hp : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
  exact hn.not_ge (below ⟨hg,hu,he,by omega,Real.sq_sqrt (by positivity),hp⟩ hb hs hd)

end
end SharpMoore
