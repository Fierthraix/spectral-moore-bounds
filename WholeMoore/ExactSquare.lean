module

public import ArtinStrict
public import SquareDefs
public import TailArtin

/-!
# Largest odd square divisors of shifted primes

For odd d, requiring d² to divide q+1 and (dp)² not to divide q+1
for every odd prime p identifies the maximal odd square precisely.
-/

@[expose] public section
noncomputable section
namespace MooreDensity
open Finset Filter Asymptotics Real
open scoped Classical Topology

def exactSquareSet (d X : ℕ) : Finset ℕ :=
  X.primesLE.filter fun q => q%4=3 ∧ d^2 ∣ q+1 ∧
    ∀ p : ℕ, p.Prime → 2 < p → ¬(d*p)^2 ∣ q+1

theorem mem_exactSquareSet {d X q : ℕ} :
    q ∈ exactSquareSet d X ↔ q ≤ X ∧ q.Prime ∧ q%4=3 ∧ d^2 ∣ q+1 ∧
      ∀ p : ℕ, p.Prime → 2 < p → ¬(d*p)^2 ∣ q+1 := by
  rw [exactSquareSet,mem_filter,Nat.mem_primesLE,and_assoc]

theorem exact_square_dvd {d e X q : ℕ} (h : q ∈ exactSquareSet d X)
    (he : Odd e) (heq : e^2 ∣ q+1) : e ∣ d := by
  obtain ⟨_,_,_,hdq,hm⟩ := mem_exactSquareSet.mp h
  let g := d.gcd e
  have hg : 0 < g := Nat.gcd_pos_of_pos_right d he.pos
  have hgd : g ∣ d := Nat.gcd_dvd_left _ _
  have hge : g ∣ e := Nat.gcd_dvd_right _ _
  have hc : (d/g).Coprime (e/g) := Nat.coprime_div_gcd_div_gcd hg
  by_cases ho : e/g = 1
  · have he' := Nat.mul_div_cancel' hge
    rw [ho,mul_one] at he'
    rwa [← he']
  obtain ⟨p,hp,hpe⟩ := Nat.exists_prime_and_dvd ho
  have hodd := he.of_dvd_nat (dvd_trans hpe (Nat.div_dvd_of_dvd hge))
  have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm (hodd.ne_two_of_dvd_nat (dvd_refl _)))
  obtain ⟨w,hw⟩ := hdq
  have hsub : (e/g)^2 ∣ (d/g)^2*w := by
    apply Nat.dvd_of_mul_dvd_mul_left (pow_pos hg 2)
    rw [← mul_assoc,← mul_pow,← mul_pow,Nat.mul_div_cancel' hgd,Nat.mul_div_cancel' hge,← hw]
    exact heq
  have hw' := (hc.symm.pow 2 2).dvd_of_dvd_mul_left hsub
  apply (hm p hp hp2).elim
  rw [hw,mul_pow]
  exact mul_dvd_mul_left _ (dvd_trans (pow_dvd_pow_of_dvd hpe 2) hw')

def rho (d : ℕ) : ℝ := artin * squareFactor d

theorem rho_one : rho 1 = artin := by simp [rho,squareFactor]

theorem rho_three : rho 3 = artin * (8/45) := by
  unfold rho squareFactor
  rw [(by decide : Nat.Prime 3).primeFactors,prod_singleton]
  norm_num

theorem rho_three_lower : (94:ℝ)/100 < 1/2 + artin + rho 3 := by
  rw [rho_three]
  linarith [artin_strict]

end MooreDensity
end
