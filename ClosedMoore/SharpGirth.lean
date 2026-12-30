module

public import SharpLocal

/-!
# Exclusion of triangles and quadrilaterals
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {s : ℝ}
variable (h : Setup G d s)
include h


omit [DecidableEq V] in
theorem cap_bound : 2*cap d s V < (d:ℝ)+s := by
  have hd : (9:ℝ) ≤ d := by exact_mod_cast h.degree
  have hp := h.pos
  have h1 : 0 < (d:ℝ)+s := by linarith
  have hn : 0 < (Fintype.card V : ℝ) := by positivity
  unfold cap density
  field_simp
  exact h.large

theorem diag_le (i : V) : D G d s i i ≤ cap d s V := by
  simpa [R] using dupper h i i

theorem diag_sub {i j : V} (p : G.Adj i j) :
    D G d s i i ≤ cap d s V - R G i j := by
  have e := single_le_sum (f := fun a => (R G a i:ℝ)) (fun a _ => Nat.cast_nonneg _)
    ((G.mem_neighborFinset i j).mpr p)
  rw [D_eq h,rsymm i j,show R G i i = 0 by simp [R]]
  push_cast
  linarith

theorem edge_zero {i j : V} (p : G.Adj i j) : R G i j = 0 := by
  have hp := positive h (u G s i + u G s j)
  simp only [expand,expand_r,← D.eq_def,dsymm h j i] at hp
  by_contra h0
  have hh : (1:ℝ) ≤ R G i j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  have hj := diag_sub h p.symm
  rw [rsymm j i] at hj
  have hb : 1-cap d s V ≤ D G d s i j := by linarith [diag_sub h p]
  rw [D_eq h] at hb
  linarith [cap_bound h, (edge_sum h p).1, mul_le_mul_of_nonneg_left hh h.pos.le]

theorem diag_eq (i : V) : D G d s i i = cap d s V := by
  rw [D_eq h]
  have e : ∑ a ∈ G.neighborFinset i, (R G a i : ℝ) = 0 := by
    apply sum_eq_zero
    intro a ha
    rw [edge_zero h (show G.Adj i a by simpa using ha).symm]
    simp
  rw [e]
  simp [R]

theorem strong_edge {i j b : V} (p : G.Adj i j) (e : G.Adj i b) (hf : 2 ≤ R G b j) :
    D G d s i j ≤ cap d s V - d := by
  rw [D_eq h,edge_zero h p]
  push_cast
  linarith [(edge_sum h p).2 b e hf]

theorem opposite {i j : V} (hf : 2 ≤ R G i j) :
    D G d s i j ≤ cap d s V - 2*s := by
  have he : (2:ℝ) ≤ R G i j := by exact_mod_cast hf
  linarith [dupper h i j,mul_le_mul_of_nonneg_left he h.pos.le]

theorem no_square (i j : V) : R G i j ≤ 1 := by
  by_contra! he
  have hij : i ≠ j := by rintro rfl; simp [R] at he
  have h2 : 2 ≤ R G i j := he
  rw [R,ite_eq_right hij] at he
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp he
  simp only [common,mem_inter,mem_neighborFinset] at ha hb
  have h3 := path_two hab hij ha.1.symm hb.1 ha.2.symm hb.2
  have h4 := positive h ((u G s i+u G s j)+(u G s a+u G s b))
  simp only [expand,expand_r,← D.eq_def,diag_eq h,dsymm h j i,dsymm h b a,
    dsymm h a i,dsymm h b i,dsymm h a j,dsymm h b j] at h4
  have h3' : 2 ≤ R G b a := by rwa [rsymm b a]
  linarith only [h4,opposite h h2,opposite h h3,cap_bound h,
    strong_edge h ha.1 hb.1 h3', strong_edge h hb.1 ha.1 h3,
    strong_edge h ha.2 hb.2 h3', strong_edge h hb.2 ha.2 h3]

theorem dist_two {i j a : V} (e : i ≠ j) (p : G.Adj i a) (q : G.Adj a j) :
    R G i j = 1 := le_antisymm (no_square h i j) (path_one e p q)

end
end SharpMoore
