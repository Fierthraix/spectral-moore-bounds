module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime

/-!
# Odd prime multiplicity and a nonsquare modulo a Mersenne factor

For each exponent d ≥ 3 some odd prime divides 2^d - 1 to odd multiplicity
and has 3 as a quadratic nonresidue. For odd d the Jacobi symbol gives the
obstruction. For even d we descend along halving, with 2^4 - 1 as a second
base case. Doubling the exponent preserves the odd prime's exact multiplicity.
-/

@[expose] public section
namespace MooreArithmetic

/-- A negative Jacobi symbol forces a negative factor of odd multiplicity. -/
theorem exists_odd_factor_of_jacobi_neg {a : ℤ} {n : ℕ} (h : jacobiSym a n = -1) :
    ∃ p u v : ℕ, p.Prime ∧ jacobiSym a p = -1 ∧
      n = p ^ (2 * v + 1) * u ∧ ¬ p ∣ u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn : n ≠ 0 := by rintro rfl; simp at h
    obtain ⟨p, hp, hpn, hj⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one h
    obtain ⟨e, m, hpm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
    rcases Nat.even_or_odd e with ⟨t, ht⟩ | ⟨t, ht⟩
    · have he0 : e ≠ 0 := by
        rintro rfl
        exact hpm (by simpa [he] using hpn)
      have hm : m ≠ 0 := by
        rintro rfl
        exact hpm (dvd_zero p)
      have hmn : m < n := by
        rw [he]
        simpa using Nat.mul_lt_mul_of_pos_right (Nat.one_lt_pow he0 hp.one_lt)
          (Nat.pos_of_ne_zero hm)
      have hjm : jacobiSym a m = -1 := by
        rw [he, jacobiSym.mul_right' a (pow_ne_zero _ hp.ne_zero) hm,
          jacobiSym.pow_right, hj, ht, ← two_mul, pow_mul] at h
        simpa using h
      obtain ⟨q, u, v, hq, hjq, hmu, hqu⟩ := ih m hmn hjm
      have hqp : ¬ q ∣ p := by
        intro hd
        rcases (Nat.dvd_prime hp).mp hd with h1 | rfl
        · exact hq.ne_one h1
        · apply hpm
          rw [hmu, pow_succ]
          exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      refine ⟨q, p ^ e * u, v, hq, hjq, ?_, ?_⟩
      · rw [he, hmu, mul_left_comm]
      · exact fun hd => ((hq.dvd_mul).mp hd).elim
          (fun hpow => hqp (hq.dvd_of_dvd_pow hpow)) hqu
    · exact ⟨p, m, t, hp, hj, ht ▸ he, hpm⟩

private theorem mersenne_jacobi {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    jacobiSym 3 (2 ^ d - 1) = -1 := by
  have h4 : 2 ^ d % 4 = 0 :=
    Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (show 2 ≤ d by omega))
  have h3 : 2 ^ d ≡ 2 [MOD 3] := by
    obtain ⟨k, hk⟩ := hodd
    rw [hk, pow_succ, pow_mul]
    simpa using ((show 2 ^ 2 ≡ 1 [MOD 3] by decide).pow k).mul_right 2
  unfold Nat.ModEq at h3
  have h8 : 2 ^ d % 12 = 8 := by
    have hi := Nat.mod_lt (2 ^ d) (by decide : 0 < 12)
    have h4' : (2 ^ d % 12) % 4 = 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 12), h4]
    have h3' : (2 ^ d % 12) % 3 = 2 := by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 12), h3]
    omega
  have h7 : (2 ^ d - 1) % 12 = 7 := by
    have hmod : 2 ^ d ≡ 8 [MOD 12] := h8
    exact Nat.ModEq.sub (Nat.two_pow_pos d) (by decide : 1 ≤ 8) hmod (Nat.ModEq.refl 1)
  rw [jacobiSym.mod_right 3 (Nat.odd_iff.mpr (by omega : (2 ^ d - 1) % 2 = 1))]
  change jacobiSym 3 ((2 ^ d - 1) % 12) = -1
  rw [h7]
  norm_num

private theorem odd_prime_not_dvd_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ p ∣ 2 := fun h => ((Nat.dvd_prime Nat.prime_two).mp h).elim hp.ne_one hp2

/-- Every Mersenne number of exponent at least three has an odd prime
to an odd multiplicity at which 3 is a quadratic nonresidue. -/
theorem mersenne_factor_nonsquare_three {d : ℕ} (hd : 3 ≤ d) :
    ∃ p u v : ℕ, p.Prime ∧ p ≠ 2 ∧ ¬ IsSquare (3 : ZMod p) ∧
      2 ^ d - 1 = p ^ (2 * v + 1) * u ∧ ¬ p ∣ u := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases Nat.even_or_odd d with ⟨k, hk⟩ | hodd
    · by_cases h4 : d = 4
      · rw [h4]
        refine ⟨5, 3, 0, by norm_num, by decide, ?_, by decide, by decide⟩
        simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one
          (show jacobiSym 3 5 = -1 by norm_num)
      obtain ⟨p, u, v, hp, hp2, hns, hfac, hu⟩ := ih k (by omega) (by omega)
      have hnot : ¬ p ∣ 2 ^ k + 1 := by
        intro hplus
        have hminus : p ∣ 2 ^ k - 1 := by
          rw [hfac, pow_succ]
          exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
        have hsub := Nat.dvd_sub hplus hminus
        have hpos := Nat.two_pow_pos k
        rw [show 2 ^ k + 1 - (2 ^ k - 1) = 2 by omega] at hsub
        exact odd_prime_not_dvd_two hp hp2 hsub
      refine ⟨p, (2 ^ k + 1) * u, v, hp, hp2, hns, ?_, ?_⟩
      · have hsq := Nat.mul_self_sub_mul_self_eq (2 ^ k) 1
        rw [one_mul] at hsq
        rw [hk, pow_add, hsq, hfac, mul_left_comm]
      · exact fun h => ((hp.dvd_mul).mp h).elim hnot hu
    · obtain ⟨p, u, v, hp, hj, hfac, hu⟩ :=
        exists_odd_factor_of_jacobi_neg (mersenne_jacobi hd hodd)
      refine ⟨p, u, v, hp, ?_, ?_, hfac, hu⟩
      · rintro rfl
        norm_num at hj
      · simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hj

/-- The same obstruction holds for 2^r - 2, for every r ≥ 4. -/
theorem mersenne_nonsquare_three {r : ℕ} (hr : 4 ≤ r) :
    ∃ ℓ u v : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ¬ IsSquare (3 : ZMod ℓ) ∧
      2 ^ r - 2 = ℓ ^ (2 * v + 1) * u ∧ ¬ ℓ ∣ u := by
  obtain ⟨p, u, v, hp, hp2, hns, hfac, hu⟩ :=
    mersenne_factor_nonsquare_three (d := r - 1) (by omega)
  refine ⟨p, u * 2, v, hp, hp2, hns, ?_, ?_⟩
  · rw [← mul_assoc, ← hfac, Nat.sub_mul, one_mul, ← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ r)]
  · exact fun h => ((hp.dvd_mul).mp h).elim hu (odd_prime_not_dvd_two hp hp2)

end MooreArithmetic
