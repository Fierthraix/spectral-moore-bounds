module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sizes of the shifted parameter rectangles

The class parameter m is below the square root of both original side
lengths. Rounding the two rescaled lengths costs a factor at most 25
after multiplication by m². Halving the logarithmic scale costs at most 8.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox.Wide

open Finset

def axis (m j : ℕ) := (4*2^j)/m + 1

def digit (f : Bool) : ℝ := if f then 1/2 else 1/4

theorem digit_cases (f : Bool) : digit f = 1/4 ∨ digit f = 1/2 := by
  cases f <;> simp [digit]

/-- The rectangles are large enough to sieve at half the smaller scale. -/
theorem axis_size (i j d m : ℕ) (hi : 2*i+2 ≤ min j d)
    (hm : m ∈ Ico (2^i) (2^(i+1))) :
    2^(min j d / 2) ≤ axis m j ∧ 2^(min j d / 2) ≤ axis m d ∧ m ≤ 2^(min j d) := by
  obtain ⟨hlo,hup⟩ := mem_Ico.mp hm
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hlo
  have h (a : ℕ) (ha : min j d ≤ a) : 2^(min j d / 2) ≤ axis m a := by
    unfold axis
    apply Nat.le_succ_of_le
    apply (Nat.le_div_iff_mul_le hm0).mpr
    calc
      _ ≤ 2^(min j d / 2) * 2^(i+1) := Nat.mul_le_mul_left _ hup.le
      _ ≤ 2^a := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)
  exact ⟨h j (min_le_left _ _),h d (min_le_right _ _),
    hup.le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

private theorem axis_product {m a : ℕ} (hm : m ≤ 2^a) :
    (m:ℝ) * axis m a ≤ 5 * (2:ℝ)^a := by
  have h : m * axis m a ≤ 5 * 2^a := by
    rw [axis,mul_add,mul_one]
    have h' := Nat.mul_div_le (4*2^a) m
    omega
  exact_mod_cast h

private theorem half_scale (M : ℕ) (f : Bool) :
    (1+(M:ℝ))^(7/4+digit f) ≤ 8*(1+((M/2:ℕ):ℝ))^(7/4+digit f) := by
  have h : 1+(M:ℝ) ≤ 2*(1+((M/2:ℕ):ℝ)) := by
    exact_mod_cast (show 1+M ≤ 2*(1+M/2) by omega)
  have hr : 0 ≤ 7/4+digit f ∧ 7/4+digit f ≤ ((3:ℕ):ℝ) := by
    cases f <;> norm_num [digit]
  have ht : (2:ℝ)^(7/4+digit f) ≤ 8 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hr.2).trans
    rw [Real.rpow_natCast]
    norm_num
  apply (Real.rpow_le_rpow (by positivity) h hr.1).trans
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_right ht (by positivity)

/-- Simultaneous loss from both side lengths and from the sieve cutoff. -/
theorem axis_ratio (i j d m : ℕ) (f : Bool) (hi : 2*i+2 ≤ min j d)
    (hm : m ∈ Ico (2^i) (2^(i+1))) :
    (m:ℝ)^2 * axis m d * axis m j * (1+((min j d:ℕ):ℝ))^(37/50:ℝ) /
        (1+((min j d / 2:ℕ):ℝ))^(7/4+digit f) ≤
      256*(2:ℝ)^(j+d)/(1+((min j d:ℕ):ℝ))^(7/4+digit f-37/50) := by
  have h := (axis_size i j d m hi hm).2.2
  have hd := axis_product (h.trans (Nat.pow_le_pow_right (by decide) (min_le_right _ _)))
  have hj := axis_product (h.trans (Nat.pow_le_pow_right (by decide) (min_le_left _ _)))
  have hp : (m:ℝ)^2 * axis m d * axis m j ≤ 25*(2:ℝ)^(j+d) := by
    rw [pow_add]
    calc
      _ = ((m:ℝ)*axis m d)*((m:ℝ)*axis m j) := by ring
      _ ≤ (5*(2:ℝ)^d)*(5*(2:ℝ)^j) := mul_le_mul hd hj (by positivity) (by positivity)
      _ = _ := by ring
  rw [Real.rpow_sub (by positivity),div_div_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hp (by positivity))
    (half_scale (min j d) f) (by positivity) (by positivity))
  calc
    _ = 200*(2:ℝ)^(j+d)*(1+((min j d:ℕ):ℝ))^(37/50:ℝ) *
        (1+((min j d / 2:ℕ):ℝ))^(7/4+digit f) := by ring
    _ ≤ _ := by gcongr; norm_num

end MooreDensity.DetBox.Wide
end
