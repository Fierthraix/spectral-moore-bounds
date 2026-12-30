module

public import SharpShell

/-!
# A Cauchy–Schwarz estimate for the overlap of two second neighborhoods
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

def mark (S : Finset V) : V → ℝ := fun i => if i ∈ S then 1 else 0

omit [Nonempty V] in
theorem mark_dot (S : Finset V) (z : V → ℝ) :
    mark S ⬝ᵥ z = ∑ i ∈ S, z i := by
  simp [dotProduct,mark]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {s : ℝ}
variable (h : Setup G d s)
include h

omit h [Nonempty V] in
theorem mark_bound (S : Finset V) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (p : G.Adj x y) :
    pair (form G d s) (mark S) (mark S) < s*S.card + ((d-s)/Fintype.card V)*S.card^2 := by
  rw [pair,mark_dot]
  have he : ∑ j, mark S j = (S.card:ℝ) := by simp [mark]
  have hp (j : V) : 0 ≤ mark S j := by unfold mark; split <;> norm_num
  calc
    _ < ∑ _i ∈ S, (s + ((d-s)/Fintype.card V)*S.card) := by
      apply sum_lt_sum
      · intro i hi
        rw [m_apply,he,show mark S i = 1 by simp [mark,hi]]
        have hn : 0 ≤ ∑ a ∈ G.neighborFinset i, mark S a := sum_nonneg fun a _ => hp a
        linarith only [hn]
      · refine ⟨x,hx,?_⟩
        rw [m_apply,he,show mark S x = 1 by simp [mark,hx]]
        have hn := single_le_sum (f := mark S) (fun a _ => hp a)
          ((G.mem_neighborFinset x y).mpr p)
        rw [show mark S y = 1 by simp [mark,hy]] at hn
        linarith only [hn]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem outside_pair (i j : V) :
    pair (form G d s) (mark (outside G i j)) (u G s i + u G s j) =
      2*density d V * (outside G i j).card := by
  rw [pair,mark_dot,mulVec_add]
  calc
    _ = ∑ _ ∈ outside G i j, (2*density d V) := by
      apply sum_congr rfl
      intro a ha
      simp [outside,mem_shell] at ha
      have hi : R G a i = 0 := by rw [rsymm]; have := no_square h i a; omega
      have hj : R G a j = 0 := by rw [rsymm]; have := no_square h j a; omega
      rw [Pi.add_apply,mu h,mu h,hi,hj]
      push_cast
      ring
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

theorem edge_bound {i j : V} (p : G.Adj i j) :
    pair (form G d s) (u G s i + u G s j) (u G s i + u G s j) ≤
      4*cap d s V - 2*((d:ℝ)-1) := by
  simp only [expand,expand_r,← D.eq_def,dsymm h j i,diag_eq h]
  rw [D_eq h,edge_zero h p]
  push_cast
  linarith [(edge_sum h p).1]

omit [DecidableEq V] h [Nonempty V] in
theorem outside_small {k n y o : ℝ} (hk : 9 ≤ k) (hy : 0 < y) (he : y^2 = k)
    (hnp : 0 < n) (ho : 0 < o)
    (hw : (2*(k*(k-1)/n)*o)^2 <
      (y*o+((k-y)/n)*o^2) * (4*(k*(k-1)/n*(k+y))-2*(k-1))) :
    (y-1)*o < 2*k*(k+y)-n := by
  have hm : (k-y)/n * (k+y) = k*(k-1)/n := by field_simp; linarith
  have ha : (k-y)/n * o < (2*k*(k+y)/n-1)*y := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(k-1)*o by
      exact mul_nonneg (by linarith) ho.le)
    have hb : (k-y)/n*(k*(k-1)/n*(k+y)) = (k*(k-1)/n)^2 := by
      linear_combination (k*(k-1)/n)*hm
    linear_combination hw + 4*o^2*hb
  have hf : (k-y)*o < (2*k*(k+y)-n)*y := by field_simp at ha; linarith
  apply lt_of_mul_lt_mul_right _ hy.le
  linarith only [hf,congrArg (fun a => a * o) he]

theorem outside_bound {i j : V} (p : G.Adj i j) :
    (2*d^2 ≤ Fintype.card V → (outside G i j).card < 3*d) ∧
    (17 ≤ d → 3*(outside G i j).card + 4 ≤ 10*d) := by
  let b := mark (outside G i j)
  let w := u G s i + u G s j
  have hi : i ∈ outside G i j := by simp [outside,self_out,mem_shell,edge_zero h p.symm]
  have hj : j ∈ outside G i j := by simp [outside,self_out,mem_shell,edge_zero h p]
  have hp := card_pos.mpr ⟨i,hi⟩
  have hl := cs h b w
  unfold b w at hl
  rw [outside_pair h] at hl
  have hpos : 0 < (2*density d V * (outside G i j).card)^2 := by
    have hk : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by have := h.degree; omega)
    unfold density
    have := sub_pos.mpr hk
    positivity
  have hw : 0 < pair (form G d s) w w :=
    pos_of_mul_pos_right (hpos.trans_le hl) (positive h b)
  have hm := mark_bound (d := d) (s := s) _ hi hj p
  have ht := hl.trans_lt ((mul_lt_mul_of_pos_right hm hw).trans_le
    (mul_le_mul_of_nonneg_left (edge_bound h p) ((positive h b).trans hm.le)))
  have := outside_small (k := d) (n := Fintype.card V) (o := (outside G i j).card)
    (by exact_mod_cast h.degree) h.pos h.root (by positivity) (by exact_mod_cast hp) ht
  have hd : (9:ℝ) ≤ d := by exact_mod_cast h.degree
  have hs := h.root
  have hs0 := h.pos
  have h3 : 3 ≤ s := by nlinarith
  constructor
  · intro hn
    suffices (↑(outside G i j).card:ℝ) < 3*d by exact_mod_cast this
    have hn' : 2*(d:ℝ)^2 ≤ Fintype.card V := by exact_mod_cast hn
    by_contra! he
    nlinarith only [this,hn',mul_le_mul_of_nonneg_left he (show 0 ≤ s-1 by linarith),
      mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) d)]
  · intro h17
    have h17' : (17:ℝ) ≤ d := by exact_mod_cast h17
    have h4 : 41/10 ≤ s := by nlinarith
    have hnn : 2*d^2 < Fintype.card V + 2*d := by
      have he : 2*(d:ℝ)^2 < Fintype.card V + 2*d := by linarith [h.large]
      exact_mod_cast he
    have hnl : 2*(d:ℝ)^2+1 ≤ Fintype.card V + 2*d := by exact_mod_cast hnn
    have hb : (s-1)*((outside G i j).card - 2*(d:ℝ)) ≤ 4*d-1 := by linarith
    by_contra! he
    have he' : 10*(d:ℝ)+1 ≤ 3*(outside G i j).card + 4 := by exact_mod_cast he
    have hg : 0 ≤ (↑(outside G i j).card:ℝ) - 2*d := by linarith
    linarith [mul_le_mul_of_nonneg_right h4 hg]

theorem overlap_bound {i j : V} (p : G.Adj i j) (hn : 2*d^2 ≤ Fintype.card V) :
    (ball G i ∩ ball G j).card + Fintype.card V < 2*d^2+d := by
  rw [inter_size h p]
  have he := (outside_bound h p).1 hn
  have e : (outside G i j).card + (shell G i ∪ shell G j).card = Fintype.card V :=
    card_compl_add_card _
  have f := card_inter_add_card_union (shell G i) (shell G j)
  have := shell_size h i
  have := shell_size h j
  omega

theorem overlap_further {i j : V} (p : G.Adj i j) (hd : 17 ≤ d) :
    3*((ball G i ∩ ball G j).card + Fintype.card V)+4 ≤ 6*d^2+4*d := by
  rw [inter_size h p]
  have he := (outside_bound h p).2 hd
  have e : (outside G i j).card + (shell G i ∪ shell G j).card = Fintype.card V :=
    card_compl_add_card _
  have f := card_inter_add_card_union (shell G i) (shell G j)
  have := shell_size h i
  have := shell_size h j
  omega

omit [DecidableEq V] [Nonempty V] in
theorem size_floor : 2*d^2 < Fintype.card V + 2*d := by
  have he : 2*(d:ℝ)^2 < Fintype.card V + 2*d := by linarith [h.large]
  exact_mod_cast he

end
end SharpMoore
