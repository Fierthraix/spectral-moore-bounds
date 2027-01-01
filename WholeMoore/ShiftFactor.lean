module

public import WideInitial
public import ShiftCost
public import ShiftArithmetic
public import Average

/-!
# The fixed-coordinate factor in both orientations

For fixed x the prefilter controls the proportion of retained classes.
For fixed y a half is charged at each distinct prime divisor. The cost
of omitting the same primes in the sieve is included in both estimates.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox.Wide
open Finset

theorem averageWeight_nonneg (f : Bool) (m : ℕ) : 0 ≤ averageWeight 20 (digit f) m :=
  Average.nonneg (by norm_num) (by cases f <;> norm_num [digit]) m

theorem pre_factor (f : Bool) (e n : ℤ) (m : ℕ) (z : ℕ × ℕ) (hm : 0<m)
    (hz : z ∈ initial f m) (he : e=1 ∨ e= -1) (hn : n=1 ∨ n= -1) :
    ((pre f e n m z).card:ℝ)*tilt f m*Soft.sliceFactor m ≤
      (m:ℝ)^2*averageWeight 20 (digit f) m := by
  have h : ((pre f e n m z).card:ℝ)*tilt f m ≤
      (m:ℝ)^2 * ∏ p ∈ m.primeFactors, (if p^2 ∣ m then 1 else digit f+20/(p:ℝ)) := by
    cases f
    · simp only [pre,tilt,digit,Bool.false_eq_true,ite_false,mul_one]
      apply (preProduct_bound e n m (firstU m z) z.2 z.1 hm (cop_initial hz) he hn).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply prod_le_prod₀
      · intro p _
        split <;> positivity
      · intro p _
        split
        · exact le_rfl
        · exact add_le_add_right (div_le_div_of_nonneg_right (by norm_num) (by positivity)) _
    · simp only [pre,tilt,digit,ite_true,card_product,card_range,← sq,Nat.cast_pow]
      rw [← prod_const]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply prod_le_prod₀ (fun _ _ => by norm_num)
      intro p _
      split
      · norm_num
      · exact le_add_of_nonneg_right (by positivity)
  apply (mul_le_mul_of_nonneg_right h (zero_le_one.trans (Soft.sliceFactor_ge_one m))).trans
  rw [mul_assoc,mul_comm _ (Soft.sliceFactor m),averageWeight,prod_mul_distrib,Soft.sliceFactor]

end MooreDensity.DetBox.Wide
end
