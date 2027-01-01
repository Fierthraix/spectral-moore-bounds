module

public import EvenException
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace MooreDensity

open Asymptotics Filter Real

/-- The growth bound for even-class exceptions is negligible even
on the scale of the prime counting function. -/
theorem even_little :
    (fun X : ℕ => ((evenExceptions X).card : ℝ)) =o[atTop]
    (fun X : ℕ => (X : ℝ)/Real.log X) := by
  let C := 2 / log 2
  have ha : (fun x : ℝ => C^2 * log x ^ 3) =o[atTop] (fun x : ℝ => √x) := by
    simpa only [rpow_natCast, ← sqrt_eq_rpow] using
      (isLittleO_log_rpow_rpow_atTop (↑(3 : ℕ)) (by norm_num : (0 : ℝ) < 1/2)).const_mul_left (C^2)
  refine isLittleO_iff.mpr (fun ε hε => ?_)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    (ha.comp_tendsto tendsto_natCast_atTop_atTop).bound hε] with X hX h
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hlog : 0 < log (X:ℝ) := hl.trans_le (log_le_log (by norm_num) hx)
  have hs : (↑X.sqrt : ℝ) ≤ √(X:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le X
  have hb : (↑(Nat.log 2 X.sqrt) : ℝ) + 1 ≤ C * log X := by
    have h₁ : (↑(Nat.log 2 X) : ℝ) ≤ log X / log 2 := by
      simpa only [logb, Nat.cast_ofNat] using natLog_le_logb X 2
    have h₂ : (1:ℝ) ≤ log X / log 2 := (one_le_div hl).mpr (log_le_log (by norm_num) hx)
    calc
      _ ≤ ↑(Nat.log 2 X) + (1:ℝ) := by
        gcongr
        exact Nat.sqrt_le_self _
      _ ≤ log X / log 2 + log X / log 2 := add_le_add h₁ h₂
      _ = C * log X := by unfold C; ring
  change ‖C^2 * log X ^ 3‖ ≤ ε * ‖√(X:ℝ)‖ at h
  rw [norm_of_nonneg (by positivity),norm_of_nonneg (by positivity)] at h
  rw [norm_of_nonneg (by positivity),norm_of_nonneg (by positivity)]
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hlog).mpr
  have hcard : ((evenExceptions X).card : ℝ) ≤ ↑X.sqrt * (↑(Nat.log 2 X.sqrt) + (1:ℝ))^2 := by
    exact_mod_cast card_evenExceptions X
  calc
    _ ≤ (↑X.sqrt * (↑(Nat.log 2 X.sqrt) + (1:ℝ))^2) * log X :=
      mul_le_mul_of_nonneg_right hcard hlog.le
    _ ≤ (√(X:ℝ) * (C * log X)^2) * log X := by gcongr
    _ = √(X:ℝ) * (C^2 * log X ^ 3) := by ring
    _ ≤ √(X:ℝ) * (ε * √(X:ℝ)) := by gcongr
    _ = ε * (X:ℝ) := by rw [mul_left_comm, ← sq, sq_sqrt (by positivity)]

end MooreDensity
