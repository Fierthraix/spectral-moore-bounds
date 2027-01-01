module

public import Window
public import TailLimit

/-!
# The moving bound holds at a relative density one set of primes
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open SharpMoore.General Finset Filter Asymptotics
open scoped Classical Topology

theorem sqrt_count :
    (fun X : ℕ => (X.sqrt:ℝ)) =o[atTop] (fun X : ℕ => (X:ℝ)/Real.log X) := by
  apply IsBigO.trans_isLittleO _ triple_little
  apply isBigO_of_le
  intro X
  simp only [Real.norm_eq_abs,Nat.abs_cast]
  apply Nat.cast_le.mpr
  have h : (Icc 1 X.sqrt).card ≤ (tripleCount X).card := by
    apply card_le_card_of_injOn (fun d => (d,1,1))
    · intro d hd
      have hd' := mem_Icc.mp hd
      simpa [tripleCount,factorTriples] using
        (show ((1 ≤ d ∧ d ≤ X.sqrt) ∧ 1 ≤ X.sqrt) ∧ d ≤ X.sqrt from
          ⟨⟨hd',by omega⟩,hd'.2⟩)
    · exact fun _ _ _ _ e => congrArg Prod.fst e
  simpa [Nat.card_Icc] using h

theorem window_little {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) :
    (fun X : ℕ => ((allPrimeExceptions (InWindow H) X).card:ℝ)) =o[atTop]
      (fun X : ℕ => (X:ℝ)/Real.log X) := by
  have hall := all_prime_little odd_restriction even_restriction
  apply IsBigO.trans_isLittleO _
    ((sqrt_count.add hall).add (square_tail_little (moving_tendsto hH)))
  apply isBigO_of_le
  intro X
  have hsub : allPrimeExceptions (InWindow H) X ⊆
      (range X.sqrt ∪ allPrimeExceptions Restricted X) ∪ squareTail X (moving H X) := by
    intro q h
    obtain ⟨hX,hp,hb⟩ := mem_allPrimeExceptions.mp h
    simp only [mem_union,mem_range,mem_allPrimeExceptions,mem_squareTail,hX,hp,true_and]
    by_contra! hh
    obtain ⟨⟨hx,hr⟩,hc⟩ := hh
    exact hb (window_of_small_squares H hr (by omega) fun d hd => le_of_not_gt
      fun hgt => hc d hgt hd)
  have h := card_le_card hsub
  have h₁ := card_union_le (range X.sqrt) (allPrimeExceptions Restricted X)
  have h₂ := card_union_le (range X.sqrt ∪ allPrimeExceptions Restricted X)
    (squareTail X (moving H X))
  rw [card_range] at h₁
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  exact_mod_cast (show (allPrimeExceptions (InWindow H) X).card ≤
    X.sqrt + (allPrimeExceptions Restricted X).card +
    (squareTail X (moving H X)).card by omega)

theorem ratio_of_negligible {F : ℕ → Prop}
    (h : (fun X : ℕ => ((allPrimeExceptions F X).card:ℝ)) =o[atTop]
      (fun X : ℕ => (X:ℝ)/Real.log X)) :
    Tendsto (fun X : ℕ => ((X.primesLE.filter (fun q => F (q+1))).card:ℝ) / X.primeCounting)
      atTop (𝓝 1) := by
  have hπ : (fun X : ℕ => (X:ℝ)/Real.log X) ~[atTop] (fun X : ℕ => (X.primeCounting:ℝ)) := by
    simpa only [Function.comp_def,Nat.floor_natCast] using
      Nat.isEquivalent_primeCounting.symm.comp_tendsto tendsto_natCast_atTop_atTop
  have ht := h.trans_isEquivalent hπ
  have hl := tendsto_const_nhds (x:=(1:ℝ)) |>.sub ht.tendsto_div_nhds_zero
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with X hx
  have hc : ((X.primesLE.filter (fun q => F (q+1))).card:ℝ) +
      ((allPrimeExceptions F X).card:ℝ) = X.primeCounting := by
    rw [allPrimeExceptions,← Nat.cast_add,card_filter_add_card_filter_not,
      Nat.primesLE_card_eq_primeCounting]
  have hx' : (X.primeCounting:ℝ) ≠ 0 := by positivity
  apply sub_eq_iff_eq_add.mpr
  rw [← add_div,hc,div_self hx']


theorem almost_all_window {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) :
    Tendsto (fun X : ℕ =>
      ((X.primesLE.filter (fun q => InWindow H (q+1))).card:ℝ) / X.primeCounting)
      atTop (𝓝 1) :=
  ratio_of_negligible (window_little hH)

end
end MooreDensity

