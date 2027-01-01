module

public import BaerBlocks

/-!
# From a graph of order 2(k²−√k) to an affine plane of order k

The graph reduction already provides class labels on each half. Keep those
labels visible while passing to the incidence matrix, to permit its completion.
-/

@[expose] public section

namespace MooreGeometry

open Finset Matrix SharpMoore SharpMoore.General MooreGap SimpleGraph ProjectiveMoore

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {k a b : ℕ}

private theorem labeled_of_setup (h : Setup G k (Real.sqrt k)) (hk : 17 ≤ k)
    (x : V) (ha : 0 < a) (hc : ∀ v, (twins G v).card = a)
    (hb : b * a = (oddSet G x).card) :
    Nonempty (Labeled ↥(oddSet G x) (Fin b) k a) := by
  have hn : 2*k^2 ≤ Fintype.card V ∨ 17 ≤ k := Or.inr hk
  obtain ⟨hp,hl⟩ := both_halves h hn x
  let P := oddSet G x
  let I := ↥P
  let e : I ≃ ↥P := Equiv.refl _
  let f : I ≃ ↥(Pᶜ) := Fintype.equivOfCardEq (by
    unfold I P
    rw [Fintype.card_coe, Fintype.card_coe]
    have := hp.size
    have := hl.size
    omega)
  have hsize : b * a = Fintype.card I := hb.trans (Fintype.card_coe _).symm
  obtain ⟨s,hs,hsc,hse⟩ := class_labels h hn hp e ha hc hsize
  obtain ⟨t,ht,htc,hte⟩ := class_labels h hn hl f ha hc hsize
  obtain ⟨R,hR⟩ := slots_right s hs
  obtain ⟨U,hU⟩ := slots_right t ht
  let N := links G f e
  have hcol (j : I) : ∑ i, N i j = k := link_sum h hn hp rfl e f j
  have hrow (i : I) : ∑ j, N i j = k := by
    have ht' := link_sum h hn hl (compl_compl P).symm f e i
    rw [links_flip] at ht'
    exact ht'
  have hdual := link_gram h hn hl (compl_compl P).symm f e hte
  rw [← links_flip, transpose_transpose] at hdual
  have hgram := link_gram h hn hp rfl e f hse
  have halign := align_from_gram N s t hgram hdual hrow hcol
  let D : Incidence I (Fin b) k a :=
    ⟨N, slots s, slots t, R, U, hR, hU, slots_uniform s hsc, slots_uniform t htc,
      hgram, hdual, halign⟩
  exact ⟨⟨D,s,t,rfl,rfl,hs,ht,hsc,htc,hrow,hcol⟩⟩

/-- A graph at the Baer parameter forces a complete affine design. -/
theorem baer_plane (hk : 17 ≤ k) (ha : 1 ≤ a) (hle : a ≤ k) (he : (k-a)^2 = k)
    (hg : G.IsRegularOfDegree k) (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt k))
    (hn : Fintype.card V = 2 * (k * (k-1) + a)) : AffineBlocks k := by
  have he' : 2*(k:ℝ)*((k:ℝ)-1) < Fintype.card V := by
    rw [mul_assoc,← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ k)]
    exact_mod_cast (show 2*(k*(k-1)) < Fintype.card V by omega)
  have h : Setup G k (Real.sqrt k) :=
    ⟨hg,hs,he',by omega,Real.sq_sqrt (by positivity),Real.sqrt_pos.mpr (by positivity)⟩
  let x := Classical.arbitrary V
  obtain ⟨a',_,_,_,hcard,ht⟩ := defect h (Or.inr hk) x
  have heq : a' = a := by omega
  subst a'
  let b := k + (k-a) + 1
  have hb : b + a = 2*k + 1 := by unfold b; omega
  have hK : k * (k-1) + k = k ^ 2 := by
    have hk' : k - 1 + 1 = k := by omega
    nlinarith [congrArg (fun u => k * u) hk']
  have hsize : (oddSet G x).card = k * (k-1) + a := by
    have := side_size h (Or.inr hk) x
    omega
  have hb' : b * a = (oddSet G x).card := by
    rw [hsize]
    have hsum : (k-a) + a = k := by omega
    unfold b
    nlinarith [congrArg (fun u => u ^ 2) hsum, congrArg (fun u => u * a) hsum]
  obtain ⟨D⟩ := labeled_of_setup h hk x ha ht hb'
  have hb'' : Fintype.card (Fin b) + a = 2*k + 1 := by rw [Fintype.card_fin, hb]
  have hc : Fintype.card (↥(oddSet G x) ⊕ Fin b) = k ^ 2 + k + 1 := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    omega
  exact affine_of_matrix D.completed hc (D.completed_bit hb'') (D.completed_row hb'')
    (D.completed_gram hb'') (D.completed_dual hb'')

/-- Existence form using the same set of orders as the spectral problem. -/
theorem of_baer (hk : 17 ≤ k) (ha : 1 ≤ a) (hle : a ≤ k) (he : (k-a)^2 = k)
    (h : 2 * (k * (k-1) + a) ∈ attainable k (Real.sqrt k)) : AffineBlocks k := by
  classical
  obtain ⟨V,fv,G,dg,hc,hg,hs,hn⟩ := h
  have := hc.nonempty
  exact baer_plane hk ha hle he hg hs hn

end MooreGeometry
