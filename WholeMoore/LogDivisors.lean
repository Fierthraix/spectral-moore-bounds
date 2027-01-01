module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# An elementary fourth-power divisor bound

For a prime p and an exponent e, the ratio (e+1)^4 / p^e is decreasing
from e = 5 onwards. Only primes below 16 need constants exceeding one.
The product of those six integer constants is 19680 < 12^4.
-/

@[expose] public section
noncomputable section
namespace MooreDensity

open Finset

private def cost (p : ℕ) : ℕ :=
  if p = 2 then 41
  else if p = 3 then 10
  else if p = 5 then 4
  else if p = 7 then 3
  else if p = 11 ∨ p = 13 then 2
  else 1

private theorem cost_pos (p : ℕ) : 1 ≤ cost p := by
  unfold cost
  split_ifs <;> decide

private theorem small_cost (p e : ℕ) (hp : p.Prime) (he : e < 6) :
    (e+1)^4 ≤ cost p * p^e := by
  by_cases h : p < 16
  · have cert : ∀ p : Fin 16, p.val.Prime → ∀ e : Fin 6,
        (e.val+1)^4 ≤ cost p.val * p.val^e.val := by decide +kernel
    exact cert ⟨p,h⟩ hp ⟨e,he⟩
  · have cert : ∀ e : Fin 6, (e.val+1)^4 ≤ 16^e.val := by decide +kernel
    apply le_trans (cert ⟨e,he⟩)
    exact (Nat.pow_le_pow_left (le_of_not_gt h) e).trans
      (Nat.le_mul_of_pos_left _ (cost_pos p))

private theorem factor_cost (p e : ℕ) (hp : p.Prime) :
    (e+1)^4 ≤ cost p * p^e := by
  induction e with
  | zero => exact small_cost p 0 hp (by decide)
  | succ e ih =>
    by_cases h : e+1 < 6
    · exact small_cost p (e+1) hp h
    have hh := Nat.pow_le_pow_left (show 6 * (e+1+1) ≤ 7 * (e+1) by omega) 4
    rw [mul_pow, mul_pow] at hh
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 6^4)
    calc
      _ ≤ 7^4 * (e+1)^4 := hh
      _ ≤ (6^4 * p) * (cost p * p^e) :=
        Nat.mul_le_mul (le_trans (by decide : 7^4 ≤ 6^4*2) (Nat.mul_le_mul_left _ hp.two_le)) ih
      _ = _ := by rw [pow_succ p e]; ac_rfl

private theorem cost_bound (S : Finset ℕ) : ∏ p ∈ S, cost p ≤ 12^4 := by
  have he : (∏ p ∈ S ∩ range 16, cost p) = ∏ p ∈ S, cost p := by
    refine prod_subset inter_subset_left ?_
    intro p hp hn
    have hh : ¬p < 16 := fun h => hn (mem_inter.mpr ⟨hp,mem_range.mpr h⟩)
    unfold cost
    split_ifs <;> omega
  rw [← he]
  apply le_trans (prod_le_prod_of_subset_of_one_le inter_subset_right
    (fun p _ _ => cost_pos p))
  decide +kernel

theorem log_divisors (n : ℕ) : n.divisors.card^4 ≤ 12^4*n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [Nat.card_divisors hn, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (cost p * p^(n.factorization p)) :=
      prod_le_prod fun p hp => factor_cost _ _ (Nat.prime_of_mem_primeFactors hp)
    _ ≤ _ := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
      exact Nat.mul_le_mul_right _ (cost_bound _)

theorem log_square_divisors (j : ℕ) :
    (j^2 * (j^2-1)).divisors.card ≤ 12*j := by
  rw [← Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0), mul_pow]
  refine (log_divisors _).trans (Nat.mul_le_mul_left _ ?_)
  rw [show j^4 = j^2 * j^2 by rw [← pow_add]]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

end MooreDensity
end
