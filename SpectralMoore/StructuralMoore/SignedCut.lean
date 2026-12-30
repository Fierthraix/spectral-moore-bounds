module

public import CutMatrix
import all OddCut

/-!
# Signed cuts for arbitrary squarefree degree

The diagonal correction records the character of −1 at each prime.
For a divisor y, the signed Laplacian tests the negative of the opposite
product at a prime of y and the positive product at every other prime.
A matrix certificate restricts all nontrivial solutions to one divisor.
-/

@[expose] public section
namespace MooreArithmetic
open Matrix

/-- The bit of the quadratic character of −1 at p. -/
def minusBit (p : ℕ) : ZMod 2 := if jacobiSym (-1) p = -1 then 1 else 0

/-- The directed binary Laplacian corrected by the character of −1. -/
def signedLap (s : Finset ℕ) : Matrix s s (ZMod 2) :=
  residueLap s + Matrix.diagonal (fun p => minusBit p.val)

/-- A single product witnesses that every nonzero kernel vector of the
signed Laplacian is the indicator of the prime divisors of c. -/
def SignedCertificate (k c : ℕ) : Prop :=
  ∃ (root : k.primeFactors) (B : Matrix k.primeFactors k.primeFactors (ZMod 2)),
    B * signedLap k.primeFactors = 1 -
      Matrix.of (fun i j => if j = root then cutVector k.primeFactors c.primeFactors i else 0)

private theorem signed_square {p : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime) (hps : p ∉ s)
    (hsq : IsSquare (-(↑(∏ q ∈ s, q) : ZMod p))) :
    ((s.filter fun q : ℕ => jacobiSym q p = -1).card : ZMod 2) + minusBit p = 0 := by
  let _ : Fact (p.Prime) := ⟨hp⟩
  have hn : ∀ q ∈ s, ¬ p ∣ q := by
    intro q hq hd
    rcases (Nat.dvd_prime (hs q hq)).mp hd with h | rfl
    · exact hp.ne_one h
    · exact hps hq
  let n := (s.filter fun q : ℕ => jacobiSym q p = -1).card
  have hj : jacobiSym (-1) p * (-1) ^ n ≠ -1 := by
    rw [show (-1 : ℤ) ^ n = jacobiSym (↑(∏ q ∈ s, q) : ℤ) p from
      (prod_jacobi_sign hp s hn).symm, ← jacobiSym.mul_left, neg_one_mul]
    intro hh
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hh
    simpa only [Int.cast_neg, Int.cast_natCast] using hsq
  change (n : ZMod 2) + minusBit p = 0
  have hnz : jacobiSym (-1) p ≠ 0 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, ne_eq, legendreSym.eq_zero_iff]
    simp
  rcases jacobiSym.trichotomy (-1) p with h | h | h
  · exact (hnz h).elim
  · have he : Even n := Nat.not_odd_iff_even.mp
      (fun ho => hj (by rw [h, one_mul, ho.neg_one_pow]))
    rw [minusBit, h, ← ZMod.natCast_mod n 2, Nat.even_iff.mp he]
    decide
  · have ho : Odd n := by
      rcases Nat.even_or_odd n with he | ho
      · exact (hj (by rw [h, he.neg_one_pow, mul_one])).elim
      · exact ho
    rw [minusBit, h, ← ZMod.natCast_mod n 2, Nat.odd_iff.mp ho]
    decide

/-- The two families of square conditions yield a binary kernel vector. -/
theorem signed_cut_kernel {k y : ℕ} (hs : Squarefree k) (hy : y ∣ k)
    (hres : ∀ p : ℕ, p.Prime → p ∣ k → ¬ p ∣ k / p →
      (p ∣ y → IsSquare (-(↑(k / y) : ZMod p))) ∧
      (¬ p ∣ y → IsSquare (↑y : ZMod p))) :
    signedLap k.primeFactors *ᵥ cutVector k.primeFactors y.primeFactors = 0 := by
  have hsub := Nat.primeFactors_mono hy hs.ne_zero
  have hsf := Squarefree.squarefree_of_dvd hy hs
  have hprod := Nat.prod_primeFactors_of_squarefree hsf
  funext i
  obtain ⟨p, hp⟩ := i
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hexa : ¬ p ∣ k / p :=
    fun h => Nat.squarefree_iff_prime_squarefree.mp hs p hpr
      ((Nat.dvd_div_iff_mul_dvd hd).mp h)
  obtain ⟨hpos, hneg⟩ := hres p hpr hd hexa
  rw [signedLap, Matrix.add_mulVec, Pi.add_apply, residueLap_apply,
    Matrix.mulVec_diagonal, Pi.zero_apply]
  dsimp only [cutVector]
  by_cases hpy : p ∈ y.primeFactors
  · have heq : crossing k.primeFactors y.primeFactors p =
        (k.primeFactors \ y.primeFactors).filter fun q : ℕ => jacobiSym q p = -1 := by
      ext q
      simp only [crossing, Finset.mem_filter, Finset.mem_sdiff, hpy, true_iff, and_assoc]
    rw [heq, ite_eq_left hpy, mul_one]
    apply signed_square hpr _ (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1)
      (fun h => (Finset.mem_sdiff.mp h).2 hpy)
    rw [Nat.prod_primeFactors_sdiff_of_squarefree hs hsub, hprod]
    exact hpos (Nat.dvd_of_mem_primeFactors hpy)
  · have heq : crossing k.primeFactors y.primeFactors p =
        y.primeFactors.filter fun q : ℕ => jacobiSym q p = -1 := by
      ext q
      simp only [crossing, Finset.mem_filter, hpy, false_iff, not_not]
      exact ⟨fun h => h.2, fun h => ⟨hsub h.1, h⟩⟩
    rw [heq, ite_eq_right hpy, mul_zero, add_zero, ZMod.natCast_eq_zero_iff,
      Nat.dvd_iff_mod_eq_zero, ← Nat.even_iff, ← Nat.not_odd_iff_even]
    intro ho
    have hns := nonsquare_prod hpr y.primeFactors
      (fun _ hq => Nat.prime_of_mem_primeFactors hq) hpy ho
    rw [hprod] at hns
    exact hns (hneg (fun h => hpy (hpr.mem_primeFactors h hsf.ne_zero)))

/-- Read the matrix certificate against a kernel vector. -/
theorem SignedCertificate.support {k c : ℕ} (hc : SignedCertificate k c)
    (x : k.primeFactors → ZMod 2) (hx : signedLap k.primeFactors *ᵥ x = 0) :
    x = 0 ∨ x = cutVector k.primeFactors c.primeFactors := by
  obtain ⟨root, B, cert⟩ := hc
  have h₀ : B *ᵥ signedLap k.primeFactors *ᵥ x = 0 := by rw [hx, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, cert, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h₀
  have he (i : k.primeFactors) :
      x i = cutVector k.primeFactors c.primeFactors i * x root := by
    have h := congrFun h₀ i
    simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
  have hb : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  rcases hb (x root) with h | h
  · exact Or.inl (funext fun i => by rw [he i, h, mul_zero, Pi.zero_apply])
  · exact Or.inr (funext fun i => by rw [he i, h, mul_one])

/-- A single matrix identity leaves only c as a possible nontrivial
divisor meeting all the signed square conditions. -/
theorem signed_cut_unique {k y c : ℕ} (hs : Squarefree k) (hc : c ∣ k)
    (hcert : SignedCertificate k c) (hy : y ∣ k) (h1 : 1 < y)
    (hres : ∀ p : ℕ, p.Prime → p ∣ k → ¬ p ∣ k / p →
      (p ∣ y → IsSquare (-(↑(k / y) : ZMod p))) ∧
      (¬ p ∣ y → IsSquare (↑y : ZMod p))) : y = c := by
  have hsub := Nat.primeFactors_mono hy hs.ne_zero
  rcases hcert.support _ (signed_cut_kernel hs hy hres) with hz | he
  · obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr h1
    have h := congrFun hz (⟨p, hsub hp⟩ : k.primeFactors)
    simp [cutVector, hp] at h
  · have heq : y.primeFactors = c.primeFactors := by
      ext p
      by_cases hp : p ∈ k.primeFactors
      · have h := congrFun he (⟨p, hp⟩ : k.primeFactors)
        by_cases hpy : p ∈ y.primeFactors <;> by_cases hpc : p ∈ c.primeFactors <;>
          simp [cutVector, hpy, hpc] at h ⊢
      · exact ⟨fun h => (hp (hsub h)).elim,
          fun h => (hp (Nat.primeFactors_mono hc hs.ne_zero h)).elim⟩
    have hp := Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd hy hs)
    rw [heq, Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd hc hs)] at hp
    exact hp.symm

end MooreArithmetic
