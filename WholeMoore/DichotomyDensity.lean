module

public import Dichotomy
public import TailArtin

/-!
# A lower relative density for the two possible endpoint values

The exact progression and the squarefree odd-part progression are
disjoint. Only a set of relative density zero must be removed from
the second one to apply the geometric dichotomy.
-/

@[expose] public section
noncomputable section
namespace MooreDensity

open Finset Filter Asymptotics
open scoped Classical Topology

private theorem dichotomy_count (X : ℕ) :
    (primeSuccesses Exact X).card + (artinSuccess X).card ≤
      (X.primesLE.filter (fun q => Dichotomy (q+1))).card +
      (allPrimeExceptions Restricted X).card := by
  have hd : Disjoint (primeSuccesses Exact X) (artinSuccess X) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    have := (mem_primeSuccesses.mp hq).2.2.2.1
    have := (mem_artinSuccess.mp hq').2.2.1
    omega
  rw [← card_union_of_disjoint hd]
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro q hq
  rw [mem_union]
  rcases mem_union.mp hq with h|h
  · obtain ⟨_,hu,hp,_,he⟩ := mem_primeSuccesses.mp h
    exact Or.inl (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hu,hp⟩,he.dichotomy⟩)
  · obtain ⟨hu,hp,_,hf⟩ := mem_artinSuccess.mp h
    by_cases hr : Restricted (q+1)
    · exact Or.inl (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hu,hp⟩,hr.dichotomy hf⟩)
    · exact Or.inr (mem_allPrimeExceptions.mpr ⟨hu,hp,hr⟩)

/-- Lower relative density of primes whose degree q+1 satisfies
the dichotomy, with explicit projective versus affine criteria. -/
theorem dichotomy_density :
    (1:ℝ)/2 + artin ≤ liminf (fun X : ℕ =>
      ((X.primesLE.filter (fun q => Dichotomy (q+1))).card:ℝ) / X.primeCounting) atTop := by
  have hπ : (fun X : ℕ => (X:ℝ)/Real.log X) ~[atTop] (fun X : ℕ => (X.primeCounting:ℝ)) := by
    simpa only [Function.comp_def,Nat.floor_natCast] using
      Nat.isEquivalent_primeCounting.symm.comp_tendsto tendsto_natCast_atTop_atTop
  have hs := (all_prime_little odd_restriction even_restriction).trans_isEquivalent hπ
  have h := (contribution.add artin_density).sub hs.tendsto_div_nhds_zero
  rw [sub_zero] at h
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun X : ℕ =>
      ((X.primesLE.filter (fun q => Dichotomy (q+1))).card:ℝ) / X.primeCounting) := by
    refine ⟨1, eventually_map.mpr (Eventually.of_forall fun X => ?_)⟩
    apply div_le_one_of_le₀ _ (by positivity)
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Nat.cast_le.mpr (card_filter_le _ _)
  rw [← h.liminf_eq]
  apply liminf_le_liminf _ h.isBoundedUnder_ge hb.isCoboundedUnder_ge
  refine Eventually.of_forall fun X => ?_
  rw [sub_le_iff_le_add,← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast dichotomy_count X

/-- The lower relative density exceeds 87 percent. -/
theorem dichotomy_density_gt :
    (87:ℝ)/100 < liminf (fun X : ℕ =>
      ((X.primesLE.filter (fun q => Dichotomy (q+1))).card:ℝ) / X.primeCounting) atTop := by
  exact lt_of_lt_of_le (by linarith [artin_lower]) dichotomy_density

end MooreDensity
end
