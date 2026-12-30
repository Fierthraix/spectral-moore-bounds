module

public import BlockIncidence
public import DegreeResidue
public import SpectralInterval

/-!
# The exact degree-thirty spectral Moore maximum on a closed interval
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Matrix Finset SimpleGraph MooreGap


theorem order_thirty {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hg : G.IsRegularOfDegree 30)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt 30)) : Fintype.card V ≤ 1742 := by
  classical
  by_contra! hn
  have h : Setup G 30 (Real.sqrt 30) := by
    refine ⟨hg,hs,?_,by decide,?_,by positivity⟩
    · have he : (1742:ℝ) < Fintype.card V := by exact_mod_cast hn
      norm_num
      linarith
    · norm_num
  let x := Classical.arbitrary V
  obtain ⟨a,ha,hu,hd,hv,ht⟩ := defect h (Or.inr (by decide)) x
  change a ∣ 870 at hd
  change Fintype.card V = 2*(870+a) at hv
  have hc : ∀ z : Fin 31, 1 < z.val → z.val ∣ 870 →
      (z.val = 2 ∨ z.val = 6 ∨ z.val = 10) ∨
      (z.val = 3 ∨ z.val = 5 ∨ z.val = 15 ∨ z.val = 29 ∨ z.val = 30) := by decide
  have ht' := hc ⟨a,by omega⟩ (show 1 < a by omega) hd
  obtain ⟨c,hc⟩ := hd
  have hb : (c+1)*a = 870+a := by rw [hc]; ring
  obtain ⟨D⟩ := configuration h x ha ht hv hb
  have hh : Fintype.card (Fin (c+1))*a = 870+a := by rwa [Fintype.card_fin]
  rcases ht' with e|e
  · exact quotient_excludes D.Q a hh D.quotient e
  · exact residue_excludes D (Fintype.card_fin _) hh e

open ProjectiveMoore

/-- The bound includes both endpoints, in particular the cutoff √30. -/
theorem thirty_closed {b : ℝ} (hl : Real.sqrt 29 ≤ b) (hu : b ≤ Real.sqrt 30) :
    IsGreatest (attainable 30 b) 1742 := by
  constructor
  · have hp : IsPrimePow 29 :=
      (isPrimePow_nat_iff _).mpr ⟨29,1,by decide,by decide,rfl⟩
    exact projective_power hp (by norm_num; exact hl)
  · rintro n ⟨V,hv,G,he,hc,hg,hs,rfl⟩
    have := hc.nonempty
    exact order_thirty G hg (fun v t hv hz ev => (hs v t hv hz ev).trans hu)

theorem thirty_maximum : IsGreatest (attainable 30 (Real.sqrt 30)) 1742 :=
  thirty_closed (Real.sqrt_le_sqrt (by norm_num)) le_rfl

end
end SharpMoore
