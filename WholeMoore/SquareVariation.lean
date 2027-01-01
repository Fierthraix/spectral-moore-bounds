module

public import SquareDistribution
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Total variation for the largest odd square in a shifted prime

The masses are relative to all primes, with support only on the
progression 3 modulo 4. Their absolute differences converge to zero
in sum. In particular any family of odd roots, even one changing
with X, has vanishing absolute error against the limiting law.
-/

@[expose] public section
noncomputable section
namespace MooreDensity
open Finset Filter Asymptotics Real
open scoped Classical Topology

/-- Relative mass of each odd root at finite X. -/
def rootMass (X d : ℕ) : ℝ :=
  if Odd d then ((exactSquareSet d X).card:ℝ)/X.primeCounting else 0

/-- Limiting relative mass, extended by zero to even arguments. -/
def rootLaw (d : ℕ) : ℝ := if Odd d then rho d else 0

/-- Restriction of the progression by an arbitrary property of its maximal root. -/
def rootFamily (P : ℕ → Prop) (X : ℕ) : Finset ℕ :=
  X.primesLE.filter fun q => ∃ d : ℕ, Odd d ∧ P d ∧ q ∈ exactSquareSet d X

private theorem rootRatio_sum (P : ℕ → Prop) (X : ℕ) :
    HasSum (fun d => if P d then rootMass X d else 0)
      (((rootFamily P X).card:ℝ)/X.primeCounting) := by
  let D := (oddThrough (X+1)).filter P
  have hs {d q : ℕ} (h : q ∈ exactSquareSet d X) (hd : Odd d) (hp : P d) : d ∈ D := by
    obtain ⟨hx,_,_,hdiv,_⟩ := mem_exactSquareSet.mp h
    have hle := Nat.le_of_dvd (by omega : 0<q+1) (dvd_trans (dvd_pow_self d (by decide)) hdiv)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hd⟩,hp⟩
  have ho {d : ℕ} (hd : d ∈ D) : Odd d := (mem_filter.mp (mem_filter.mp hd).1).2
  have he : rootFamily P X = roots D X := by
    ext q
    constructor
    · intro h
      obtain ⟨_,d,hd,hp,hq⟩ := mem_filter.mp h
      exact mem_biUnion.mpr ⟨d,hs hq hd hp,hq⟩
    · intro h
      obtain ⟨d,hd,hq⟩ := mem_biUnion.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp hq).1,d,ho hd,(mem_filter.mp hd).2,hq⟩
  have hdis : (↑D : Set ℕ).PairwiseDisjoint (fun d => exactSquareSet d X) := by
    intro d hd e he hne
    rw [Function.onFun,Finset.disjoint_left]
    intro q hq hq'
    exact hne (Nat.dvd_antisymm
      (exact_square_dvd hq' (ho hd) (mem_exactSquareSet.mp hq).2.2.2.1)
      (exact_square_dvd hq (ho he) (mem_exactSquareSet.mp hq').2.2.2.1))
  rw [he,roots,card_biUnion hdis,Nat.cast_sum,sum_div]
  have hD : ∀ d ∉ D, (if P d then rootMass X d else 0) = 0 := by
    intro d hd
    unfold rootMass
    split
    next hp =>
      split
      next hodd =>
        have h0 : exactSquareSet d X = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun q hq => hd (hs hq hodd hp)
        simp [h0]
      next => rfl
    next => rfl
  have ht := hasSum_sum_of_ne_finset_zero (L:=SummationFilter.unconditional ℕ) hD
  convert! ht using 1
  apply sum_congr rfl
  intro d hd
  rw [ite_eq_left (mem_filter.mp hd).2,rootMass,ite_eq_left (ho hd)]

private theorem rootMass_sum (X : ℕ) :
    HasSum (rootMass X)
      (((X.primesLE.filter (fun q => 4 ∣ q+1)).card:ℝ)/X.primeCounting) := by
  have he : rootFamily (fun _ => True) X = X.primesLE.filter (fun q => 4 ∣ q+1) := by
    ext q
    rw [rootFamily,mem_filter,mem_filter]
    constructor
    · rintro ⟨hq,d,_,_,h⟩
      have := (mem_exactSquareSet.mp h).2.2.1
      exact ⟨hq,by omega⟩
    · rintro ⟨hq,h⟩
      obtain ⟨d,ho,hd⟩ := exists_exact_square hq (by omega)
      exact ⟨hq,d,ho,trivial,hd⟩
  simpa only [he,ite_true] using rootRatio_sum (fun _ => True) X

private theorem rootMass_nonneg (X d : ℕ) : 0 ≤ rootMass X d := by
  unfold rootMass
  split <;> positivity

private theorem mass_limit (d : ℕ) : Tendsto (fun X => rootMass X d) atTop (𝓝 (rootLaw d)) := by
  by_cases h : Odd d
  · simpa only [rootMass,rootLaw,ite_eq_left h] using exact_square_density d h
  · simp only [rootMass,rootLaw,ite_eq_right h]
    exact tendsto_const_nhds

private theorem law_nonneg (d : ℕ) : 0 ≤ rootLaw d :=
  ge_of_tendsto (mass_limit d) (Eventually.of_forall (fun X => rootMass_nonneg X d))

/-- Convergence of the entire discrete mass function in absolute sum. -/
theorem square_variation :
    Tendsto (fun X => ∑' d, |rootMass X d - rootLaw d|) atTop (𝓝 0) := by
  let f := fun X d => min (rootMass X d) (rootLaw d)
  have h₀ (X d) : 0 ≤ f X d := le_min (rootMass_nonneg X d) (law_nonneg d)
  have h₁ (X d) : f X d ≤ rootLaw d := min_le_right _ _
  have htotal : HasSum rootLaw (1/2) := rho_total
  have hs (X : ℕ) : Summable (f X) :=
    Summable.of_nonneg_of_le (h₀ X) (h₁ X) htotal.summable
  have hm : Tendsto (fun X => ∑' d, f X d) atTop (𝓝 (∑' d, rootLaw d)) := by
    apply tendsto_tsum_of_dominated_convergence htotal.summable
    · intro d
      simpa only [min_self] using (mass_limit d).min (tendsto_const_nhds (x:=rootLaw d))
    · exact Eventually.of_forall fun X d => by rw [norm_of_nonneg (h₀ X d)]; exact h₁ X d
  rw [htotal.tsum_eq] at hm
  have h4 := shifted_prime_ratio 4 (by decide)
  rw [show Nat.totient 4=2 by decide,Nat.cast_ofNat,← one_div] at h4
  have h := (h4.add (tendsto_const_nhds (x:=(1:ℝ)/2))).sub (hm.const_mul 2)
  rw [show (1:ℝ)/2+1/2-2*(1/2)=0 by norm_num] at h
  apply h.congr
  intro X
  symm
  apply HasSum.tsum_eq
  apply (((rootMass_sum X).add htotal).sub ((hs X).hasSum.mul_left 2)).congr_fun
  intro d
  unfold f
  rcases le_total (rootMass X d) (rootLaw d) with hd|hd
  · rw [min_eq_left hd,abs_of_nonpos (sub_nonpos.mpr hd)]
    ring
  · rw [min_eq_right hd,abs_of_nonneg (sub_nonneg.mpr hd)]
    ring

/-- Arithmetic mass of any selection of maximal odd square roots. -/
def rootSubmass (P : ℕ → Prop) : ℝ :=
  ∑' d, if P d then rootLaw d else 0

theorem root_error (P : ℕ → Prop) (X : ℕ) :
    ‖((rootFamily P X).card:ℝ)/X.primeCounting - rootSubmass P‖ ≤
    ∑' d, |rootMass X d - rootLaw d| := by
  have hl : Summable rootLaw := rho_total.summable
  have hs : Summable (fun d => if P d then rootLaw d else 0) := by
    apply Summable.of_nonneg_of_le _ _ hl
    · intro d; split; exacts [law_nonneg d,le_rfl]
    · intro d; split; exacts [le_rfl,law_nonneg d]
  have ht := rootRatio_sum P X
  rw [← ht.tsum_eq,rootSubmass,← ht.summable.tsum_sub hs]
  have hdiff := (ht.summable.sub hs).norm
  apply (norm_tsum_le_tsum_norm hdiff).trans
  apply hdiff.tsum_le_tsum _ ((rootMass_sum X).summable.sub hl).abs
  intro d
  rw [Real.norm_eq_abs]
  split
  next => exact le_rfl
  next => simp

/-- Uniformity over every moving family of maximal odd square roots. -/
theorem root_uniform (P : ℕ → ℕ → Prop) :
    Tendsto (fun X : ℕ => ((rootFamily (P X) X).card:ℝ)/X.primeCounting - rootSubmass (P X))
      atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds square_variation
    (fun X => norm_nonneg _) (fun X => root_error (P X) X)

/-- The exact density for an arbitrary fixed set of odd roots. -/
theorem root_family_density (P : ℕ → Prop) :
    Tendsto (fun X : ℕ => ((rootFamily P X).card:ℝ)/X.primeCounting)
      atTop (𝓝 (rootSubmass P)) := by
  have h := (root_uniform (fun _ => P)).add (tendsto_const_nhds (x:=rootSubmass P))
  simpa only [zero_add,sub_add_cancel] using h

end MooreDensity
end
