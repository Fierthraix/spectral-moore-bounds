module

public import Factors
public import Mathlib.Data.Nat.Squarefree

/-!
# Truncating the orthogonal sieve by the product of its indices
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open Finset Real

def shortSets (P : Finset ℕ) (D : ℕ) :=
  P.powerset.filter (fun s => (∏ p ∈ s, p) ≤ D)

def weightMass (P : Finset ℕ) (g : ℕ → ℝ) (D : ℕ) : ℝ :=
  ∑ s ∈ shortSets P D, score g s

variable {P : Finset ℕ} {g : ℕ → ℝ} {D : ℕ}

theorem shortSets_card (hp : ∀ p ∈ P, Nat.Prime p) :
    (shortSets P D).card ≤ D := by
  have h (s : Finset ℕ) (hs : s ∈ shortSets P D) : ∀ p ∈ s, Nat.Prime p :=
    fun p h => hp p (mem_powerset.mp (mem_filter.mp hs).1 h)
  refine le_trans (b:=(Icc 1 D).card) ?_ (by simp)
  apply card_le_card_of_injOn (fun s => ∏ p ∈ s, p)
  · intro s hs
    exact mem_Icc.mpr ⟨prod_pos (fun p hp => (h s hs p hp).pos),(mem_filter.mp hs).2⟩
  · intro s hs t ht e
    exact (Nat.primeFactors_prod (h s hs)).symm.trans
      ((congrArg Nat.primeFactors e).trans (Nat.primeFactors_prod (h t ht)))

theorem score_total (hg : ∀ p ∈ P, g p < 1) :
    (∑ s ∈ P.powerset, score g s) * (∏ p ∈ P, (1-g p)) = 1 := by
  unfold score
  rw [← prod_one_add, ← prod_mul_distrib]
  exact prod_eq_one fun p hp => by
    have h : 1 - g p ≠ 0 := (sub_pos.mpr (hg p hp)).ne'
    field_simp
    ring

theorem score_marginal (hg : ∀ p ∈ P, g p < 1) {p : ℕ} (hp : p ∈ P) :
    (∑ s ∈ P.powerset, if p ∈ s then score g s else 0) =
      (∑ s ∈ P.powerset, score g s) * g p := by
  let f (q : ℕ) : ℝ := if q=p then 0 else g q/(1-g q)
  have ht (s : Finset ℕ) :
      (if p ∈ s then score g s else 0) = score g s - (∏ q ∈ s, f q) := by
    by_cases h : p ∈ s
    · rw [ite_eq_left h,prod_eq_zero h (show f p=0 by simp [f]),sub_zero]
    · rw [ite_eq_right h,eq_sub_iff_add_eq,zero_add]
      exact prod_congr rfl fun q hq => ite_eq_right (by rintro rfl;exact h hq)
  simp_rw [ht]
  rw [sum_sub_distrib,←prod_one_add]
  unfold score
  rw [←prod_one_add,← mul_prod_erase P _ hp,← mul_prod_erase P _ hp]
  have he : (∏ q ∈ P.erase p, (1+f q)) =
      ∏ q ∈ P.erase p, (1+g q/(1-g q)) :=
    prod_congr rfl fun q hq => by simp only [f,ite_eq_right (mem_erase.mp hq).1]
  rw [he,show f p=0 by simp [f]]
  have : 1 - g p ≠ 0 := (sub_pos.mpr (hg p hp)).ne'
  field_simp
  ring

theorem mean_log (hp : ∀ p ∈ P, Nat.Prime p) (hg : ∀ p ∈ P, g p < 1) :
    (∑ s ∈ P.powerset, score g s * log (↑(∏ p ∈ s, p) : ℝ)) =
      (∑ s ∈ P.powerset, score g s) * ∑ p ∈ P, g p * log p := by
  have h (s : Finset ℕ) (hs : s ∈ P.powerset) :
      score g s * log (↑(∏ p ∈ s, p) : ℝ) =
      ∑ p ∈ P, (if p ∈ s then score g s else 0) * log p := by
    rw [Nat.cast_prod,log_prod (fun p h => Nat.cast_ne_zero.mpr
      (hp p (mem_powerset.mp hs h)).ne_zero), mul_sum]
    simp only [ite_mul, zero_mul, ← sum_filter]
    have he : P.filter (· ∈ s) = s := by
      ext p
      rw [mem_filter]
      exact and_iff_right_of_imp (fun h => mem_powerset.mp hs h)
    rw [he]
  rw [sum_congr rfl h, sum_comm,mul_sum]
  exact sum_congr rfl fun p hp' => by rw [← sum_mul,score_marginal hg hp',mul_assoc]

theorem truncation (hp : ∀ p ∈ P, Nat.Prime p)
    (h₀ : ∀ p ∈ P, 0 ≤ g p) (hg : ∀ p ∈ P, g p < 1)
    (hD : 1 < D) (hlog : 2 * (∑ p ∈ P, g p * log p) ≤ log D) :
    (∑ s ∈ P.powerset, score g s) ≤ 2 * weightMass P g D := by
  have hld : 0 < log D := log_pos (by exact_mod_cast hD)
  have hs (s : Finset ℕ) (hh : s ∈ P.powerset) : 0 ≤ score g s :=
    prod_nonneg fun p hh' => div_nonneg (h₀ p (mem_powerset.mp hh hh'))
      (sub_nonneg.mpr (hg p (mem_powerset.mp hh hh')).le)
  have hpos : 0 ≤ ∑ s ∈ P.powerset, score g s := sum_nonneg hs
  have hh := mul_le_mul_of_nonneg_left hlog hpos
  have he : (∑ s ∈ P.powerset, score g s) * log D ≤
      weightMass P g D * log D + (∑ s ∈ P.powerset, score g s * log (↑(∏ p ∈ s, p) : ℝ)) := by
    unfold weightMass shortSets
    rw [sum_filter, sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun s h => ?_
    have hq : 0 < ∏ p ∈ s, p := prod_pos fun p hh =>
      (hp p (mem_powerset.mp h hh)).pos
    split
    · exact le_add_of_nonneg_right (mul_nonneg (hs s h)
        (log_nonneg (by exact_mod_cast hq)))
    · rw [zero_mul,zero_add]
      exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
        (by exact_mod_cast (by omega : D ≤ ∏ p ∈ s, p))) (hs s h)
  rw [mean_log hp hg] at he
  apply le_of_mul_le_mul_right _ hld
  linarith

theorem inverse_mass (hp : ∀ p ∈ P, Nat.Prime p)
    (h₀ : ∀ p ∈ P, 0 ≤ g p) (hg : ∀ p ∈ P, g p < 1)
    (hD : 1 < D) (hlog : 2 * (∑ p ∈ P, g p * log p) ≤ log D) :
    1 / weightMass P g D ≤ 2 * ∏ p ∈ P, (1-g p) := by
  have h := truncation hp h₀ hg hD hlog
  have hv : 0 < ∏ p ∈ P, (1-g p) := prod_pos fun p hh => sub_pos.mpr (hg p hh)
  have hh := mul_le_mul_of_nonneg_right h hv.le
  rw [score_total hg] at hh
  have hm : 0 < weightMass P g D := by
    by_contra! hn
    have : 2*weightMass P g D * (∏ p ∈ P, (1-g p)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hv.le
    linarith
  apply (div_le_iff₀ hm).mpr
  linarith

end
end MooreDensity

