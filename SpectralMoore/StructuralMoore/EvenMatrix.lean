module

public import SignedFamily
import all OddCut

/-!
# Binary residue equations for twice an odd squarefree number

The same matrix acts on labels of odd class sizes and on labels of
complementary divisors for even class sizes. The two right sides are
zero and the column of quadratic characters of −1.
-/

@[expose] public section
namespace MooreArithmetic
open Matrix

def evenLap (s : Finset ℕ) : Matrix s s (ZMod 2) :=
  residueLap s + Matrix.diagonal (fun p => if jacobiSym (-2) p.val = -1 then 1 else 0)

def evenTarget (s : Finset ℕ) (b : Bool) : s → ZMod 2 :=
  fun p => if b then minusBit p.val else 0

private theorem sign_power {a : ℤ} {p : ℕ} (hp : p.Prime) (ha : (a : ZMod p) ≠ 0)
    (b : Bool) : jacobiSym (if b then a else 1) p =
      (-1) ^ (if b then (if jacobiSym a p = -1 then 1 else 0) else 0 : ℕ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : jacobiSym a p ≠ 0 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, ne_eq, legendreSym.eq_zero_iff]
    exact ha
  rcases jacobiSym.trichotomy a p with h | h | h
  · exact (hn h).elim
  · cases b <;> simp [h]
  · cases b <;> simp [h]

private theorem even_row {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) (hps : p ∉ s)
    (b t : Bool)
    (hq : IsSquare ((if b then (-1 : ZMod p) else 1) *
      ((if t then (-2 : ZMod p) else 1) * (↑(∏ q ∈ s, q) : ZMod p)))) :
    ((s.filter fun q : ℕ => jacobiSym q p = -1).card : ZMod 2) +
      (if t then (if jacobiSym (-2) p = -1 then 1 else 0) else 0) =
        (if b then minusBit p else 0) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : (↑(2 : ℕ) : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_prime Nat.prime_two]
      exact not_or.mpr ⟨hp.ne_one, hp2⟩
    simpa using h
  have hn : ∀ q ∈ s, ¬ p ∣ q := by
    intro q hq' hd
    rcases (Nat.dvd_prime (hs q hq')).mp hd with h | rfl
    · exact hp.ne_one h
    · exact hps hq'
  let n := (s.filter fun q : ℕ => jacobiSym q p = -1).card
  let e : ℕ := if b then (if jacobiSym (-1) p = -1 then 1 else 0) else 0
  let d : ℕ := if t then (if jacobiSym (-2) p = -1 then 1 else 0) else 0
  have he : Even (e + (d + n)) := by
    apply Nat.not_odd_iff_even.mp
    intro ho
    have hj : jacobiSym ((if b then (-1 : ℤ) else 1) *
        ((if t then (-2 : ℤ) else 1) * ↑(∏ q ∈ s, q))) p = -1 := by
      rw [jacobiSym.mul_left, jacobiSym.mul_left, prod_jacobi_sign hp s hn,
        sign_power hp (by simp : ((-1 : ℤ) : ZMod p) ≠ 0),
        sign_power hp (by simp [h2] : ((-2 : ℤ) : ZMod p) ≠ 0), ← pow_add, ← pow_add]
      exact ho.neg_one_pow
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
    push_cast
    simpa using hq
  have hz : (↑(e + (d + n)) : ZMod 2) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact he.two_dvd
  push_cast at hz
  have hsum : (↑n : ZMod 2) + d = e := by
    have hh : ∀ x y z : ZMod 2, x + (y + z) = 0 → z + y = x := by decide
    exact hh _ _ _ hz
  simpa [e,d,n,minusBit,apply_ite Nat.cast] using hsum

theorem even_matrix {m x : ℕ} (hs : Squarefree m) (hm : Odd m)
    (hx : x ∣ m) (b : Bool)
    (hres : ∀ p : ℕ, p.Prime → p ∣ m →
      (p ∣ x → IsSquare ((if b then (-1 : ZMod p) else 1) * (-2 * (↑(m/x) : ZMod p)))) ∧
      (¬ p ∣ x → IsSquare ((if b then (-1 : ZMod p) else 1) * (↑x : ZMod p)))) :
    evenLap m.primeFactors *ᵥ cutVector m.primeFactors x.primeFactors =
      evenTarget m.primeFactors b := by
  have hsub := Nat.primeFactors_mono hx hs.ne_zero
  have hsf := Squarefree.squarefree_of_dvd hx hs
  have hprod := Nat.prod_primeFactors_of_squarefree hsf
  funext i
  obtain ⟨p, hp⟩ := i
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hp2 : p ≠ 2 := by have := Nat.odd_iff.mp (hm.of_dvd_nat hd); omega
  obtain ⟨hpos, hneg⟩ := hres p hpr hd
  rw [evenLap, Matrix.add_mulVec, Pi.add_apply, residueLap_apply,
    Matrix.mulVec_diagonal]
  dsimp only [cutVector, evenTarget]
  by_cases hpx : p ∈ x.primeFactors
  · have heq : crossing m.primeFactors x.primeFactors p =
        (m.primeFactors \ x.primeFactors).filter fun q : ℕ => jacobiSym q p = -1 := by
      ext q
      simp only [crossing, Finset.mem_filter, Finset.mem_sdiff, hpx, true_iff, and_assoc]
    rw [heq, ite_eq_left hpx, mul_one]
    apply even_row hpr hp2 _ (fun _ hq => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1)
      (fun h => (Finset.mem_sdiff.mp h).2 hpx) b true
    rw [Nat.prod_primeFactors_sdiff_of_squarefree hs hsub, hprod]
    exact hpos (Nat.dvd_of_mem_primeFactors hpx)
  · have heq : crossing m.primeFactors x.primeFactors p =
        x.primeFactors.filter fun q : ℕ => jacobiSym q p = -1 := by
      ext q
      simp only [crossing, Finset.mem_filter, hpx, false_iff, not_not]
      exact ⟨fun h => h.2, fun h => ⟨hsub h.1, h⟩⟩
    rw [heq, ite_eq_right hpx, mul_zero]
    apply even_row hpr hp2 _ (fun _ hq => Nat.prime_of_mem_primeFactors hq) hpx b false
    rw [hprod]
    simpa using hneg (fun h => hpx (hpr.mem_primeFactors h hsf.ne_zero))

end MooreArithmetic
