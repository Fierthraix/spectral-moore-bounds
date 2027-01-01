module

public import Support
public import SquareDensity

/-!
# Transferring square-divisor masses to maximum-order alternatives
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open Finset Filter Asymptotics
open scoped Classical Topology

theorem list_count (D : Finset ℕ) (X : ℕ) {F : ℕ → Prop}
    (hF : ∀ k, candidates D k → F k) :
    (primeSuccesses Exact X).card + (D.biUnion (fun d => exactSquareSet d X)).card ≤
      (X.primesLE.filter (fun q => F (q+1))).card + (allPrimeExceptions Restricted X).card := by
  have hd : Disjoint (primeSuccesses Exact X) (D.biUnion (fun d => exactSquareSet d X)) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨_,_,he⟩ := mem_biUnion.mp hq'
    have := (mem_primeSuccesses.mp hq).2.2.2.1
    have := (mem_exactSquareSet.mp he).2.2.1
    omega
  rw [← card_union_of_disjoint hd]
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro q hq
  rw [mem_union]
  rcases mem_union.mp hq with h|h
  · obtain ⟨_,hu,hp,_,he⟩ := mem_primeSuccesses.mp h
    exact Or.inl (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hu,hp⟩,hF _ (he.candidates D)⟩)
  · obtain ⟨d,hd,he⟩ := mem_biUnion.mp h
    obtain ⟨hu,hp,_⟩ := mem_exactSquareSet.mp he
    by_cases hr : Restricted (q+1)
    · have hc := candidates_of_maximal hr hd (fun _ => exact_square_dvd he)
      exact Or.inl (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hu,hp⟩,hF _ hc⟩)
    · exact Or.inr (mem_allPrimeExceptions.mpr ⟨hu,hp,hr⟩)

theorem from_list_mass (D : Finset ℕ) {F : ℕ → Prop} {w : ℝ}
    (hF : ∀ k, candidates D k → F k)
    (hw : Tendsto (fun X : ℕ =>
      ((D.biUnion (fun d => exactSquareSet d X)).card:ℝ)/X.primeCounting) atTop (𝓝 w)) :
    (1:ℝ)/2 + w ≤ liminf (primeRatio (fun q => F (q+1))) atTop := by
  have hπ : (fun X : ℕ => (X:ℝ)/Real.log X) ~[atTop] (fun X : ℕ => (X.primeCounting:ℝ)) := by
    simpa only [Function.comp_def,Nat.floor_natCast] using
      Nat.isEquivalent_primeCounting.symm.comp_tendsto tendsto_natCast_atTop_atTop
  have hs := (all_prime_little odd_restriction even_restriction).trans_isEquivalent hπ
  have h := (contribution.add hw).sub hs.tendsto_div_nhds_zero
  rw [sub_zero] at h
  rw [← h.liminf_eq]
  apply liminf_le_liminf _ h.isBoundedUnder_ge (primeRatio_upper _).isCoboundedUnder_ge
  refine Eventually.of_forall fun X => ?_
  unfold primeRatio
  rw [sub_le_iff_le_add,← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast list_count D X hF

end
end MooreDensity

