module

public import SharpGirth

/-!
# Sizes of second neighborhoods
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

def shell (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) := univ.filter (fun j => R G i j = 1)

def ball (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) := insert i (shell G i)

def outside (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :=
  (shell G i ∪ shell G j)ᶜ

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {s : ℝ}
variable (h : Setup G d s)


omit [Nonempty V] in
theorem mem_shell (i j : V) : j ∈ shell G i ↔ R G i j = 1 := by simp [shell]

omit [Nonempty V] in
theorem self_out (i : V) : i ∉ shell G i := by simp [mem_shell,R]

include h
theorem shell_size (i : V) : (shell G i).card + d = d^2 := by
  let A := G.adjMatrix ℝ
  have he : ∑ j, (A*A) i j = (d:ℝ)^2 := by
    have e := congrFun (show (A*A) *ᵥ (fun _ => 1) = fun _ => (d:ℝ)^2 by
      rw [← mulVec_mulVec,reg_const (reg_graph G h.reg),reg_const (reg_graph G h.reg)]
      simp [sq]) i
    simpa [mulVec,dotProduct] using e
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
  simp_rw [e] at he
  rw [sum_add_distrib,sum_boole,sum_ite_eq'] at he
  simp only [mem_univ,ite_true] at he
  unfold shell
  exact_mod_cast he

theorem ball_size (i : V) : (ball G i).card + d = d^2 + 1 := by
  rw [ball,card_insert_of_notMem (self_out _)]
  have := shell_size h i
  omega

theorem inter_size {i j : V} (p : G.Adj i j) :
    ball G i ∩ ball G j = shell G i ∩ shell G j := by
  have a : i ∉ shell G j := by simp [mem_shell,edge_zero h p.symm]
  have b : j ∉ shell G i := by simp [mem_shell,edge_zero h p]
  have e := p.ne
  ext u
  simp only [ball,mem_insert,mem_inter]
  grind

end
end SharpMoore
