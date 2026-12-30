module

public import PrimeCuts
public import CompositeExamples
/-!
# Prime and two-prime applications of the parity cut criterion
-/

@[expose] public section
namespace MooreArithmetic
noncomputable section
open Matrix SharpMoore SharpMoore.General


variable {r p q : ℕ}

/-- The single-prime case needs no extra congruence modulo 889. -/
theorem prime_plateau (hr : 5 ≤ r) (hm : r%6=1)
    (he : 2^r+1=3*p) (hp : p.Prime) : Plateau (2^r+1) := by
  have he' : 2^r%9=2 := by
    have h : 2^6 ≡ 1 [MOD 9] := by decide
    have e := (h.pow (r/6)).mul_right 2
    rw [← pow_mul,one_pow,one_mul,← pow_succ,show 6*(r/6)+1=r by omega] at e
    exact e
  refine cut_plateau hr (Nat.odd_iff.mpr (by omega)) rfl he ?_ hp.prime.squarefree ?_
  · intro l hl hd
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact (hl.ne_one h).elim
    · omega
  · rw [OddCut,hp.primeFactors]
    exact OddCutOn.singleton p

theorem two_factor_plateau (hr : 5 ≤ r) (ho : Odd r) (hp : p.Prime) (hq : q.Prime)
    (hp12 : p%12=1) (hq12 : q%12=7)
    (hnr : ¬IsSquare (p:ZMod q)) (he : 2^r+1=3*(p*q)) : Plateau (2^r+1) := by
  have hn : p ≠ q := by omega
  refine cut_plateau hr ho rfl he ?_ ?_ (odd_cut_two hp hq hn hnr)
  · intro l hl hd
    rcases hl.dvd_mul.mp hd with e|e
    · have := ((Nat.dvd_prime hp).mp e).resolve_left hl.ne_one
      omega
    · have := ((Nat.dvd_prime hq).mp e).resolve_left hl.ne_one
      omega
  · exact (Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr hn)).mpr
      ⟨hp.prime.squarefree,hq.prime.squarefree⟩

theorem binary49 : Plateau (2^49+1) := by
  obtain ⟨p,q,hp,hq,hp12,hq12,hnr,he⟩ := exp49
  exact two_factor_plateau (by decide) (by decide) hp hq hp12 hq12 hnr he

theorem binary67 : Plateau (2^67+1) := by
  obtain ⟨p,q,hp,hq,hp12,hq12,hnr,he⟩ := exp67
  exact two_factor_plateau (by decide) (by decide) hp hq hp12 hq12 hnr he

theorem binary73 : Plateau (2^73+1) := by
  obtain ⟨p,q,hp,hq,hp12,hq12,hnr,he⟩ := exp73
  exact two_factor_plateau (by decide) (by decide) hp hq hp12 hq12 hnr he

end
end MooreArithmetic

