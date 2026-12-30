module

public import UnitTests
public import FastCoverage

/-!
# Executable exclusion certificates

The checker computes with naturals. It checks primality, all arithmetic
premises, and a nonzero failure of Euler's criterion.
-/

@[expose] public section
namespace MooreArithmetic.FastRows
open SharpMoore.General

inductive Rule where
  | quotient | incidence | direct | projected | reducedA | reducedB
  | incOdd | incEven | quotOdd | quotEven

structure R where
  k : ℕ
  a : ℕ
  rule : Rule
  p : ℕ
  x : ℕ
  y : ℕ
  i : ℕ
  j : ℕ
  h : ℕ

def minus (p a : ℕ) := p - a%p

def sign (p h : ℕ) := if h%2 = 0 then 1 else p-1

/-- Split at 1024 before the large exponentiation. The two resulting
exponents are below 1024 whenever n is below 2²⁰. -/
def chunk (p z n : ℕ) :=
  let a := z%p
  if n < 1024 then a^n
  else (a^(n%1024) % p) * ((a^1024 % p)^(n/1024) % p)

theorem cast_chunk (p z n : ℕ) :
    ((chunk p z n : ℕ) : ZMod p) = (z:ZMod p)^n := by
  unfold chunk
  dsimp only
  split
  · rw [Nat.cast_pow,ZMod.natCast_mod]
  · simp only [Nat.cast_mul,ZMod.natCast_mod,Nat.cast_pow]
    rw [← pow_mul,← pow_add,Nat.mod_add_div]

def power (p z n : ℕ) :=
  if n = 0 then 1 else chunk p z ((n-1)%(p-1)+1) % p

def rejectValue (p z : ℕ) : Bool :=
  decide (z%p ≠ 0 ∧ chunk p z ((p-1)/2) % p ≠ 1)

/-- Each certificate names a field of UnitTests or one of its parents.
The Strong fields also cover the old valuation-one tests. -/
def check (w : R) : Bool :=
  let ⟨k,a,rule,p,x,y,i,j,h⟩ := w
  let b := k*(k-1)/a+1
  let d := k+(minus p a)
  let q := power p d (b-1) * k^2
  let s := sign p h
  let main := decide (k*(k-1)+a+b = 2*h ∧ k = p^(2*i+1)*x ∧ x%p ≠ 0)
  let small := decide (a < k ∧ b+1 = 2*h ∧ k-a = p^(2*i+1)*x ∧ x%p ≠ 0)
  (FastCoverage.primeCheck p && decide (p ≠ 2)) &&
    match rule with
    | .quotient => rejectValue p q
    | .incidence => decide (k%p ≠ 0) &&
        rejectValue p (power p k (k*(k-1)+a-b) * q)
    | .direct => main && rejectValue p (s * (1+minus p b))
    | .projected => main && decide (a%p ≠ 0) && rejectValue p (s * power p (minus p a) b)
    | .reducedA => small && rejectValue p (s * minus p a)
    | .reducedB => small && rejectValue p (s * minus p b)
    | .incOdd => main && decide (a = p^(2*j+1)*y) && rejectValue p (s * power p (x*y) b)
    | .incEven => main && decide (a = p^(2*j)*y) && rejectValue p (s * power p (minus p y) b)
    | .quotOdd => small && decide (a = p^(2*j+1)*y) && rejectValue p (s * (x*y))
    | .quotEven => small && decide (a = p^(2*j)*y) && rejectValue p (s * minus p y)

section
variable {p : ℕ} [Fact p.Prime]

private theorem cast_minus (a : ℕ) : ((minus p a : ℕ) : ZMod p) = -a := by
  rw [minus,Nat.cast_sub (Nat.mod_lt _ (Fact.out : p.Prime).pos).le,
    ZMod.natCast_self,ZMod.natCast_mod,zero_sub]

private theorem cast_sign (h : ℕ) : ((sign p h : ℕ) : ZMod p) = (-1)^h := by
  unfold sign
  split
  next he => rw [Nat.cast_one,(Nat.even_iff.mpr he).neg_one_pow]
  next ho =>
    rw [Nat.cast_sub (Fact.out : p.Prime).one_lt.le,Nat.cast_one,ZMod.natCast_self,
      zero_sub,(Nat.odd_iff.mpr (by omega : h%2=1)).neg_one_pow]

private theorem cast_power (z n : ℕ) :
    ((power p z n : ℕ) : ZMod p) = (z:ZMod p)^n := by
  rw [← fastPow_eq,fastPow,power]
  split <;> simp only [Nat.cast_one,ZMod.natCast_mod,cast_chunk]

private theorem nonzero {x : ℕ} (hx : x%p ≠ 0) : (x:ZMod p) ≠ 0 := by
  rwa [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]

private theorem rejected {z : ℕ} (h : rejectValue p z = true) :
    ¬ IsSquare (z:ZMod p) := by
  obtain ⟨hz,hn⟩ := of_decide_eq_true h
  apply reject (nonzero hz)
  intro he
  apply hn
  have hc : ((chunk p z ((p-1)/2):ℕ):ZMod p) = 1 := by
    rw [cast_chunk,he]
  have := congrArg ZMod.val hc
  rwa [ZMod.val_natCast,ZMod.val_one] at this

omit [Fact p.Prime] in
private theorem reducedFactor {k a i x : ℕ} (ha : a < k) (hx : k-a=p^(2*i+1)*x)
    (hu : x%p ≠ 0) : OddFactor p ((k:ℤ)-a) := by
  rw [← Nat.cast_sub ha.le]
  exact nat_factor hx (by rwa [Nat.dvd_iff_mod_eq_zero])

end

/-- Acceptance proves that the simultaneous matrix tests are impossible
at the given degree and class size. Divisor coverage is a separate task. -/
theorem exclude {w : R} (h : check w = true)
    (E : MooreArithmetic.UnitTests w.k w.a (w.k*(w.k-1)/w.a+1)) : False := by
  obtain ⟨k,a,rule,p,x,y,i,j,l⟩ := w
  unfold check at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hp,h⟩ := h
  rw [Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨hp,h2⟩ := hp
  let : Fact p.Prime := ⟨FastCoverage.prime_sound p hp⟩
  cases rule <;> simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  · have hn := rejected h
    simp only [Nat.cast_mul,Nat.cast_pow,cast_power,Nat.cast_add,cast_minus,← sub_eq_add_neg] at hn
    exact hn (E.quotient p)
  · obtain ⟨hk,h⟩ := h
    have hn := rejected h
    simp only [Nat.cast_mul,Nat.cast_pow,cast_power,Nat.cast_add,cast_minus,← sub_eq_add_neg] at hn
    exact hn (E.incidence p (nonzero hk))
  · obtain ⟨⟨hd,hx,hu⟩,h⟩ := h
    have hn := rejected h
    rw [Nat.cast_mul,cast_sign,Nat.cast_add,Nat.cast_one,cast_minus,← sub_eq_add_neg] at hn
    exact hn (E.full p h2 l hd (nat_factor hx (by rwa [Nat.dvd_iff_mod_eq_zero]))).1
  · obtain ⟨⟨⟨hd,hx,hu⟩,ha⟩,h⟩ := h
    have hn := rejected h
    rw [Nat.cast_mul,cast_sign,cast_power,cast_minus] at hn
    exact hn ((E.full p h2 l hd (nat_factor hx (by rwa [Nat.dvd_iff_mod_eq_zero]))).2
      (nonzero ha))
  · obtain ⟨⟨ha,hd,hx,hu⟩,h⟩ := h
    have hn := rejected h
    rw [Nat.cast_mul,cast_sign,cast_minus] at hn
    exact hn (E.reduced p h2 l hd (reducedFactor ha hx hu)).1
  · obtain ⟨⟨ha,hd,hx,hu⟩,h⟩ := h
    have hn := rejected h
    rw [Nat.cast_mul,cast_sign,cast_minus] at hn
    exact hn (E.reduced p h2 l hd (reducedFactor ha hx hu)).2
  · obtain ⟨⟨⟨hd,hx,hu⟩,hy⟩,h⟩ := h
    have hn := rejected h
    rw [Nat.cast_mul,cast_sign,cast_power,Nat.cast_mul] at hn
    have hs := E.incOdd p x y i j l hd (by exact_mod_cast hx) (by exact_mod_cast hy)
      (by rw [Int.cast_natCast]; exact nonzero hu)
    exact hn (by simpa only [Int.cast_natCast] using hs)
  · obtain ⟨⟨⟨hd,hx,hu⟩,hy⟩,h⟩ := h
    have hn := rejected h
    rw [Nat.cast_mul,cast_sign,cast_power,cast_minus] at hn
    have hs := E.incEven p x y i j l hd (by exact_mod_cast hx) (by exact_mod_cast hy)
      (by rw [Int.cast_natCast]; exact nonzero hu)
    exact hn (by simpa only [Int.cast_natCast] using hs)
  · obtain ⟨⟨⟨ha,hd,hx,hu⟩,hy⟩,h⟩ := h
    have hn := rejected h
    rw [Nat.cast_mul,cast_sign,Nat.cast_mul] at hn
    have hs := E.quotOdd ha p x y i j l hd
      (by rw [← Nat.cast_sub ha.le]; exact_mod_cast hx) (by exact_mod_cast hy)
      (by rw [Int.cast_natCast]; exact nonzero hu)
    exact hn (by simpa only [Int.cast_natCast] using hs)
  · obtain ⟨⟨⟨ha,hd,hx,hu⟩,hy⟩,h⟩ := h
    have hn := rejected h
    rw [Nat.cast_mul,cast_sign,cast_minus] at hn
    have hs := E.quotEven p x y i j l hd
      (by rw [← Nat.cast_sub ha.le]; exact_mod_cast hx) (by exact_mod_cast hy)
      (by rw [Int.cast_natCast]; exact nonzero hu)
    exact hn (by simpa only [Int.cast_natCast] using hs)

end MooreArithmetic.FastRows
