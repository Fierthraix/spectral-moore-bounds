module

public import OrderGap
public import OddCut
public import CutFactors
/-!
# A parity cut condition proving the full closed interval
-/

@[expose] public section
namespace MooreArithmetic
noncomputable section
open Matrix SharpMoore SharpMoore.General


variable {k a b M x y r p : ℕ}

theorem split_signs (E : Strong k a b) (hk : k%4=1) (hb : b%4=1) (ha : Odd a)
    (hy : b=y*(k-1)+1) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hf : OddFactor p k)
    (hd : p ∣ k) :
    let s := if a%4=1 then (1:ZMod p) else -1
    IsSquare (-(s * y)) ∧ (¬ p ∣ a → IsSquare (s * a)) := by
  have h := odd_residues E hk hb ha p hp hf
  have h0 : (k:ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have he : (b:ZMod p) - 1 = -(y:ZMod p) := by
    rw [hy,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega),h0]
    simp
  dsimp only at h ⊢
  rw [he,mul_neg] at h
  exact ⟨h.1,fun hn => h.2 (by rwa [ne_eq,ZMod.natCast_eq_zero_iff])⟩

def GoodPrimes (M : ℕ) := ∀ p : ℕ, p.Prime → p ∣ M → p%3=1

theorem cut_square {u : ℕ} (hp : p.Prime) (hm : p%3=1)
    (hs : IsSquare (-3 * (u:ZMod p))) : IsSquare (u:ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (-3:ZMod p) ≠ 0 := by
    rw [neg_ne_zero]
    have ht : ((3:ℕ):ZMod p) ≠ 0 := by
      rw [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_prime Nat.prime_three]
      exact not_or.mpr ⟨hp.ne_one,by omega⟩
    simpa using ht
  rw [mul_comm] at hs
  exact IsSquare.of_mul_right hn hs (negative_three hp hm)

theorem factor_three (h : GoodPrimes M) (hk : k = 3*M) : OddFactor 3 k := by
  have hm := mod_three_of_dvd h (dvd_refl M)
  exact nat_factor (v:=0) (u:=M) (by simpa using hk) (by omega)

theorem factor_of_M (h : GoodPrimes M) (hk : k=3*M) (hp : p.Prime)
    (hd : p ∣ M) (hu : ¬p ∣ M/p) : OddFactor p k := by
  have hm := h p hp hd
  have hn : ¬ p ∣ 3 := by rw [Nat.dvd_prime Nat.prime_three]; exact not_or.mpr ⟨hp.ne_one,by omega⟩
  refine nat_factor (v:=0) (u:=3*(M/p)) ?_ (fun e => (hp.dvd_mul.mp e).elim hn hu)
  rw [hk,show 2*0+1=1 by decide,pow_one,mul_left_comm,Nat.mul_div_cancel' hd]

theorem orient (h : GoodPrimes M) (hk : k=3*M) (hk4 : k%4=1)
    (ha : Odd a) (hb : b%4=1) (hxy : x*y=M)
    (cases : (a=x ∧ b=(3*y)*(k-1)+1) ∨ (a=3*x ∧ b=y*(k-1)+1))
    (E : Strong k a b) : x%4=1 := by
  have hx := mod_three_of_dvd h (x:=x) (by rw [← hxy];exact dvd_mul_right _ _)
  have hy := mod_three_of_dvd h (x:=y) (by rw [← hxy];exact dvd_mul_left _ _)
  have nd : ¬ IsSquare (-1:ZMod 3) := by decide
  have hu : 3 ∣ k := by rw [hk];exact dvd_mul_right _ _
  have hf := factor_three h hk
  rcases cases with ⟨rfl,he⟩ | ⟨he,he'⟩
  · by_contra hh
    have ht := (split_signs E hk4 hb ha he 3 (by decide) hf hu).2 (by omega)
    rw [ite_eq_right hh,← ZMod.natCast_mod,hx,Nat.cast_one,mul_one] at ht
    exact nd ht
  · by_contra hh
    have h₀ := Nat.odd_iff.mp ha
    have h₁ : a%4=1 := by omega
    have ht := (split_signs E hk4 hb ha he' 3 (by decide) hf hu).1
    rw [ite_eq_left h₁,← ZMod.natCast_mod,hy,Nat.cast_one,mul_one] at ht
    exact nd ht

theorem cut_impossible (h : GoodPrimes M) (hs : Squarefree M) (hc : OddCut M)
    (hk : k=3*M) (hk4 : k%4=1)
    (ha : Odd a) (hb : b%4=1) (hxy : x*y=M) (hx : 1 < x)
    (cases : (a=x ∧ b=(3*y)*(k-1)+1) ∨ (a=3*x ∧ b=y*(k-1)+1))
    (E : Strong k a b) : False := by
  have h4 := orient h hk hk4 ha hb hxy cases E
  have hdx : x ∣ M := ⟨y,hxy.symm⟩
  have hlt : x < M := by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hdx
    omega
  apply odd_cut_exclusion hs hc hdx hx hlt
  intro p hp hd hu
  let : Fact p.Prime := ⟨hp⟩
  have hm := h p hp hd
  have hpk : p ∣ k := by rw [hk]; exact dvd_mul_of_dvd_right hd _
  have hf := factor_of_M h hk hp hd hu
  have hnp : ¬p ∣ 3 := by
    rw [Nat.dvd_prime Nat.prime_three]
    exact not_or.mpr ⟨hp.ne_one,by omega⟩
  rw [Nat.div_eq_of_eq_mul_left (by omega : 0<x) (show M = y*x by rw [mul_comm y,hxy])]
  rcases cases with ⟨he,he'⟩|⟨he,he'⟩
  · have ht := split_signs E hk4 hb ha he' p (by omega) hf hpk
    rw [he] at ht
    simp only [h4,ite_true,one_mul,Nat.cast_mul,Nat.cast_ofNat] at ht
    refine ⟨fun _ => cut_square hp hm ?_,ht.2⟩
    rw [neg_mul]
    exact ht.1
  · have ht := split_signs E hk4 hb ha he' p (by omega) hf hpk
    rw [ite_eq_right (by omega : ¬a%4=1),he] at ht
    refine ⟨fun _ => by simpa using ht.1,fun hnx => cut_square hp hm ?_⟩
    have hu' := ht.2 (fun e => (hp.dvd_mul.mp e).elim hnp hnx)
    simpa using hu'

theorem cut_exclusion (hr : 5 ≤ r) (ho : Odd r) (hk : k=2^r+1)
    (hkm : k=3*M) (h : GoodPrimes M) (hs : Squarefree M) (hc : OddCut M) :
    NoLarger k := by
  intro a ha hu hd E
  obtain ⟨h₃,_,hd',hao,hb⟩ := proper_classes hr ho hk ha hu hd E
  have hk4 := (two_power_info hr hk).2
  rw [hkm] at hd'
  obtain ⟨d,x,hd3,hdx,hax⟩ := Nat.dvd_mul.mp hd'
  obtain ⟨y,hy⟩ := hdx
  have hc' : (a=x ∧ k*(k-1)/a+1=(3*y)*(k-1)+1) ∨ (a=3*x ∧ k*(k-1)/a+1=y*(k-1)+1) := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hd3 with rfl|rfl
    · rw [one_mul] at hax
      left
      refine ⟨hax.symm,congrArg (·+1) (Nat.div_eq_of_eq_mul_left (by omega) ?_)⟩
      rw [hkm,hy,← hax]
      ring
    · right
      refine ⟨hax.symm,congrArg (·+1) (Nat.div_eq_of_eq_mul_left (by omega) ?_)⟩
      rw [hkm,hy,← hax]
      ring
  exact cut_impossible h hs hc hkm hk4 hao hb hy.symm (by rcases hc' with h|h <;> omega) hc' E

/-- No restriction on the number of prime factors. -/
theorem cut_plateau (hr : 5 ≤ r) (ho : Odd r) (hk : k=2^r+1)
    (hkm : k=3*M) (h : GoodPrimes M) (hs : Squarefree M) (hc : OddCut M) :
    Plateau k := by
  refine conclude (two_power_info hr hk).1 ?_ (cut_exclusion hr ho hk hkm h hs hc)
  rw [hk,Nat.add_sub_cancel]
  exact Nat.prime_two.isPrimePow.pow (show r ≠ 0 by omega)

end
end MooreArithmetic

