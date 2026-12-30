module

public import MooreMersenne
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Odd prime multiplicity for the plus sign

If r is odd and at least five, then 2^r + 1 has a prime other than 3
congruent to 3 modulo 4 to odd multiplicity. The exceptional small
exponents 1 and 3 have no such prime.
-/

@[expose] public section
namespace MooreArithmetic

private theorem plus_mod_nine {r : ℕ} (ho : Odd r) (h3 : ¬ 3 ∣ r) :
    (2 ^ r + 1) % 9 = 3 ∨ (2 ^ r + 1) % 9 = 6 := by
  have hpow : 2 ^ r ≡ 2 ^ (r % 6) [MOD 9] := by
    have h := ((show 2 ^ 6 ≡ 1 [MOD 9] by decide).pow (r / 6)).mul_left (2 ^ (r % 6))
    rwa [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at h
  have hr : r % 6 = 1 ∨ r % 6 = 5 := by
    rw [Nat.odd_iff] at ho
    omega
  have h1 := hpow.add_right 1
  rcases hr with hr | hr
  · left
    rw [hr] at h1
    exact h1
  · right
    rw [hr] at h1
    exact h1

private theorem plus_jacobi {m : ℕ} (hm : m % 4 = 3) : jacobiSym (-1) m = -1 := by
  rw [jacobiSym.mod_right (-1) (Nat.odd_iff.mpr (by omega : m % 2 = 1))]
  change jacobiSym (-1) (m % 4) = -1
  rw [hm]
  norm_num

private theorem plus_cube (x : ℕ) (hx : 0 < x) :
    x ^ 3 + 1 = (x + 1) * (x ^ 2 - x + 1) ∧
    x * (x + 1) + 3 = (x ^ 2 - x + 1) + 2 * (x + 1) := by
  have h : x ≤ x ^ 2 := by
    rw [sq]
    simpa using Nat.mul_le_mul_left x hx
  constructor <;> zify [h] <;> ring

/-- For odd r ≥ 5 a prime other than 3 at which −1 is a nonsquare
divides 2^r + 1 to odd multiplicity. -/
theorem plus_factor {r : ℕ} (hr : 5 ≤ r) (ho : Odd r) :
    ∃ ℓ u v : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ≠ 3 ∧ ¬ IsSquare (-1 : ZMod ℓ) ∧
      2 ^ r + 1 = ℓ ^ (2 * v + 1) * u ∧ ¬ ℓ ∣ u := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hd : 3 ∣ r
    · by_cases h9 : r = 9
      · rw [h9]
        refine ⟨19, 27, 0, by norm_num, by decide, by decide, ?_, by decide, by decide⟩
        simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one
          (show jacobiSym (-1) 19 = -1 by norm_num)
      obtain ⟨k, hk⟩ := hd
      rw [Nat.odd_iff] at ho
      obtain ⟨p, u, v, hp, hp2, hp3, hns, hfac, hu⟩ :=
        ih k (by omega) (by omega) (Nat.odd_iff.mpr (by omega))
      obtain ⟨hcube, hadd⟩ := plus_cube (2 ^ k) (Nat.two_pow_pos k)
      have hnot : ¬ p ∣ (2 ^ k) ^ 2 - 2 ^ k + 1 := by
        intro hdiv
        have hplus : p ∣ 2 ^ k + 1 := by
          rw [hfac, pow_succ]
          exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        have h3 : p ∣ 3 := by
          apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hplus (2 ^ k))).mpr
          rw [hadd]
          exact dvd_add hdiv (dvd_mul_of_dvd_right hplus 2)
        exact ((Nat.dvd_prime Nat.prime_three).mp h3).elim hp.ne_one hp3
      refine ⟨p, u * ((2 ^ k) ^ 2 - 2 ^ k + 1), v, hp, hp2, hp3, hns, ?_, ?_⟩
      · rw [hk, mul_comm 3 k, pow_mul, hcube, hfac, mul_assoc]
      · exact fun h => ((hp.dvd_mul).mp h).elim hu hnot
    · have hmod := plus_mod_nine ho hd
      have h4 : 2 ^ r % 4 = 0 :=
        Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (show 2 ≤ r by omega))
      obtain ⟨m, hm⟩ : 3 ∣ 2 ^ r + 1 := by omega
      have hm3 : ¬ 3 ∣ m := by omega
      have hm4 : m % 4 = 3 := by omega
      obtain ⟨p, u, v, hp, hj, hfac, hu⟩ :=
        exists_odd_factor_of_jacobi_neg (plus_jacobi hm4)
      have hp3 : p ≠ 3 := by
        rintro rfl
        apply hm3
        rw [hfac, pow_succ]
        exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      refine ⟨p, 3 * u, v, hp, ?_, hp3, ?_, ?_, ?_⟩
      · rintro rfl
        norm_num at hj
      · simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
      · rw [hm, hfac, mul_left_comm]
      · intro h
        rcases hp.dvd_mul.mp h with h3 | hpu
        · exact ((Nat.dvd_prime Nat.prime_three).mp h3).elim hp.ne_one hp3
        · exact hu hpu

end MooreArithmetic
