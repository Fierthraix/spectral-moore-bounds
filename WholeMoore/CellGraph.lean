module

public import CellResidue
public import CellLabels

/-! A necessary quadratic residue for a compatible partition into odd class counts. -/

@[expose] public section

namespace MooreDensity

open Finset Matrix SimpleGraph MooreGap SharpMoore SharpMoore.General

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

/-- At each odd prime dividing k just once and coprime to the class size,
the signed discriminant of the partition must be square. -/
theorem compatible_residues (G : SimpleGraph V) [DecidableRel G.Adj] {k a c r : ℕ}
    (hk : 17 ≤ k) (hg : G.IsRegularOfDegree k)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt k))
    (hn : Fintype.card V = 2*(k*(k-1)+a)) (ha : 0 < a)
    (hb : Odd (k*(k-1)/a+1)) (hc : Odd c) (he : a = c*r) (D : CompatibleCells G r) :
    partitionResidues a c k := by
  have hv : 2*(k:ℝ)*((k:ℝ)-1) < Fintype.card V := by
    rw [mul_assoc,← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ k)]
    exact_mod_cast (show 2*(k*(k-1)) < Fintype.card V by omega)
  have h : Setup G k (Real.sqrt k) :=
    ⟨hg,hs,hv,by omega,Real.sq_sqrt (by positivity),Real.sqrt_pos.mpr (by positivity)⟩
  have hm : 2*k^2 ≤ Fintype.card V ∨ 17 ≤ k := Or.inr hk
  let x := Classical.arbitrary V
  obtain ⟨a',_,_,hdiv,hcard,hclass⟩ := defect h hm x
  have heq : a' = a := by omega
  subst a'
  obtain ⟨hp,hl⟩ := both_halves h hm x
  let P := oddSet G x
  let I := ↥P
  let e : I ≃ ↥P := Equiv.refl _
  let f : I ≃ ↥(Pᶜ) := Fintype.equivOfCardEq (by
    unfold I P
    rw [Fintype.card_coe, Fintype.card_coe]
    have := hp.size
    have := hl.size
    omega)
  let b := k*(k-1)/a+1
  have hsize : b * a = Fintype.card I := by
    unfold b I P
    rw [add_mul, Nat.div_mul_cancel hdiv, one_mul, Fintype.card_coe]
    have := hp.size
    omega
  obtain ⟨s,hsur,hsc,hse⟩ := class_labels h hm hp e ha hclass hsize
  obtain ⟨t,htur,htc,hte⟩ := class_labels h hm hl f ha hclass hsize
  obtain ⟨R,hR⟩ := slots_right s hsur
  obtain ⟨U,hU⟩ := slots_right t htur
  let N := links G f e
  have hcol (j : I) : ∑ i, N i j = k := link_sum h hm hp rfl e f j
  have hrow (i : I) : ∑ j, N i j = k := by
    have ht' := link_sum h hm hl (compl_compl P).symm f e i
    rw [links_flip] at ht'
    exact ht'
  have hdual := link_gram h hm hl (compl_compl P).symm f e hte
  rw [← links_flip, transpose_transpose] at hdual
  have hgram := link_gram h hm hp rfl e f hse
  have halign := align_from_gram N s t hgram hdual hrow hcol
  let E : Incidence I (Fin b) k a :=
    ⟨N, slots s, slots t, R, U, hR, hU, slots_uniform s hsc, slots_uniform t htc,
      hgram, hdual, halign⟩
  have hr : 0 < r := Nat.pos_of_mul_pos_left (he ▸ ha : 0 < c*r)
  have hsize' : (b*c)*r = Fintype.card I := by rw [mul_assoc,← he,hsize]
  obtain ⟨g,hg',hgc,hge⟩ := Cells.labels h hk D hp e hr hsize'
  obtain ⟨l,hl',hlc,hle⟩ := Cells.labels h hk D hl f hr hsize'
  obtain ⟨S,hS⟩ := Cells.factor D e s g hg' hse hge
  obtain ⟨T,hT⟩ := Cells.factor D f t l hl' hte hle
  obtain ⟨R',hR'⟩ := slots_right g hg'
  obtain ⟨U',hU'⟩ := slots_right l hl'
  exact Cells.partition E (slots g) (slots l) R' U' S T hR' hU'
    (slots_uniform g hgc) (slots_uniform l hlc) hS hT
    (Cells.balanced h hk D hp hl e f g l hge hle)
    he hr (by rw [Fintype.card_fin]; exact hb) hc (by simp)

end MooreDensity
