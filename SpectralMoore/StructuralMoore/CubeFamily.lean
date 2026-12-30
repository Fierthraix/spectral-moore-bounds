module

public import OrderGap
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.Prime

/-!
# The degree 54r family

For primes r > 13 congruent to 13 modulo 24 with 54r - 1 prime,
it suffices that 6r - 1 has a prime factor congruent to three modulo
four with odd valuation. At both endpoints of the list of large class
sizes, the decisive prime 3 has valuation three in the degree.
-/

@[expose] public section
namespace MooreArithmetic.CubeFamily

open SharpMoore.General

variable {k a b c r p u v : ℕ}

private theorem divisors54 (hd : a ∣ 54) : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 6 ∨
    a = 9 ∨ a = 18 ∨ a = 27 ∨ a = 54 := by
  have h : ∀ i : Fin 55, i.val ∣ 54 → i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 6 ∨ i.val = 9 ∨ i.val = 18 ∨ i.val = 27 ∨ i.val = 54 := by decide
  exact h ⟨a, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd

private theorem degree_mod (hr : r%24=13) : (54*r*(54*r-1))%4=2 := by
  rw [Nat.mul_mod, show 54*r%4=2 by omega, show (54*r-1)%4=1 by omega]

private theorem cube (hr : r%24=13) : OddFactor 3 ((54*r:ℕ):ℤ) :=
  nat_factor (v:=1) (u:=2*r) (by ring) (by omega)

private theorem refine_count (E : Strong k a (k*(k-1)/a+1))
    (hk : k=a*c) (ha : 0 < a) : Strong k a (c*(k-1)+1) := by
  have h : k*(k-1) = a*(c*(k-1)) := by rw [← mul_assoc, ← hk]
  rwa [h,Nat.mul_div_cancel_left _ ha] at E

private theorem b_mod_four (hr : r%24=13) (hc : c%4=2) :
    (c*(54*r-1)+1)%4=3 := by
  have h : (c*(54*r-1))%4=2 := by
    rw [Nat.mul_mod,hc,show (54*r-1)%4=1 by omega]
  omega

private theorem b_mod_three (hc : c%3=0) :
    (c*(54*r-1)+1)%3=1 := by
  have h : (c*(54*r-1))%3=0 := by rw [Nat.mul_mod,hc,zero_mul,Nat.zero_mod]
  omega

private theorem quotient_square (hk : 0 < k) (ha : a < k) (hb : 0 < b) (hb2 : b%2=0)
    (E : Strong k a b) : IsSquare (k-a) := by
  have hd : (0:ℚ) < (k:ℚ)-a := sub_pos.mpr (by exact_mod_cast ha)
  have hk' : (0:ℚ) < (k:ℚ) := by exact_mod_cast hk
  have he := IsSquare.of_mul_right (by positivity) E.quotient_rat (even_two.isSquare_pow _)
  obtain ⟨t,ht⟩ := Nat.odd_iff.mpr (by omega : (b-1)%2=1)
  rw [ht,pow_succ,mul_comm] at he
  apply Rat.isSquare_natCast_iff.mp
  rw [Nat.cast_sub ha.le]
  exact IsSquare.of_mul_right (by positivity) he ((even_two_mul t).isSquare_pow _)

private theorem even_class (hr : r%24=13) (ha : a < 54*r) (hc : c%2=1)
    (E : Strong (54*r) a (c*(54*r-1)+1)) : IsSquare (54*r-a) := by
  have h : (c*(54*r-1))%2=1 := by
    rw [Nat.mul_mod,hc,show (54*r-1)%2=1 by omega]
  exact quotient_square (by omega) ha (by omega) (by omega) E

private theorem nonsquare_mod (n : ℕ) (hn : n%16=12 ∨ n%16=8 ∨ n%9=3) :
    ¬ IsSquare n := by
  rintro ⟨x,rfl⟩
  have h16 : ∀ i : Fin 16, i.val*i.val%16 ≠ 12 ∧ i.val*i.val%16 ≠ 8 := by decide
  have h9 : ∀ i : Fin 9, i.val*i.val%9 ≠ 3 := by decide
  rw [Nat.mul_mod x x 16,Nat.mul_mod x x 9] at hn
  rcases hn with h|h|h
  · exact (h16 ⟨x%16,by omega⟩).1 h
  · exact (h16 ⟨x%16,by omega⟩).2 h
  · exact h9 ⟨x%9,by omega⟩ h

private theorem nonsquare_multiple (hr : r%24=13) (hl : 13 < r) (hp : r.Prime)
    (hc : 0 < c) (hu : c ≤ 52) (hne : c%24 ≠ 13) : ¬ IsSquare (r*c) := by
  apply factor_ne_square (v:=0) (u:=c) hp (by ring)
  intro hd
  have eq := Nat.eq_of_dvd_of_lt_two_mul hc.ne' hd (by omega)
  omega

private theorem reject3 (h : IsSquare (-1:ZMod 3)) : False :=
  ZMod.exists_sq_eq_neg_one_iff.mp h (by decide)

private theorem high (hr : r%24=13) (E : Strong (54*r) (54*r) (54*r)) : False := by
  have hm := degree_mod hr
  let n := 54*r*(54*r-1)+54*r+54*r
  have h := (E.full 3 (by decide) (n/2) (by unfold n; omega) (cube hr)).1
  have ho : Odd (n/2) := Nat.odd_iff.mpr (by unfold n; omega)
  have hz : ((54*r:ℕ):ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by omega)
  rw [ho.neg_one_pow,hz,sub_zero,mul_one] at h
  exact reject3 h

private theorem predecessor (hr : r%24=13)
    (E : Strong (54*r) (54*r-1) (54*r+1)) : False := by
  have hm := degree_mod hr
  let n := 54*r*(54*r-1)+(54*r-1)+(54*r+1)
  have hz : ((54*r-1:ℕ):ZMod 3) = -1 := by
    rw [← ZMod.natCast_mod,show (54*r-1)%3=2 by omega]
    decide
  have h := (E.full 3 (by decide) (n/2) (by unfold n; omega) (cube hr)).2
    (by rw [hz]; decide)
  have ho : Odd (n/2) := Nat.odd_iff.mpr (by unfold n; omega)
  rw [ho.neg_one_pow,hz,neg_neg,one_pow,mul_one] at h
  exact reject3 h

private theorem direct_three (hr : r%24=13) (ha : a%4=3) (hc : c%4=2)
    (hc3 : c%3=2) (E : Strong (54*r) a (c*(54*r-1)+1)) : False := by
  have hm := degree_mod hr
  have hb := b_mod_four hr hc
  let n := 54*r*(54*r-1)+a+(c*(54*r-1)+1)
  have h := (E.full 3 (by decide) (n/2) (by unfold n; omega) (cube hr)).1
  have he : Even (n/2) := Nat.even_iff.mpr (by unfold n; omega)
  have hz : ((c*(54*r-1)+1:ℕ):ZMod 3) = 2 := by
    have h₀ : (c*(54*r-1))%3=1 := by rw [Nat.mul_mod,hc3,show (54*r-1)%3=2 by omega]
    rw [← ZMod.natCast_mod,show (c*(54*r-1)+1)%3=2 by omega]
    decide
  rw [he.neg_one_pow,hz,one_mul,show (1:ZMod 3)-2 = -1 by decide] at h
  exact reject3 h

private theorem reduced_three (hr : r%24=13) (ha : a%9=3) (hc : c%4=2)
    (hc3 : c%3=0) (E : Strong (54*r) a (c*(54*r-1)+1)) : False := by
  have hb := b_mod_four hr hc
  have hb3 := b_mod_three (r:=r) hc3
  have hf : OddFactor 3 (((54*r:ℕ):ℤ)-a) := by
    refine ⟨18*(r:ℤ)-(a:ℤ)/3, 0, ?_, ?_⟩
    · norm_num
      omega
    · rw [ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd]
      omega
  let b := c*(54*r-1)+1
  have h := (E.reduced 3 (by decide) ((b+1)/2) (by unfold b; omega) hf).2
  have he : Even ((b+1)/2) := Nat.even_iff.mpr (by unfold b; omega)
  have hz : ((c*(54*r-1)+1:ℕ):ZMod 3) = 1 := by rw [← ZMod.natCast_mod,hb3,Nat.cast_one]
  rw [he.neg_one_pow,hz,one_mul] at h
  exact reject3 h

private theorem reduced_nine (hr : r%24=13) (hp : p.Prime) (hp4 : p%4=3)
    (hf : 6*r-1=p^(2*v+1)*u) (hu : ¬p ∣ u)
    (E : Strong (54*r) 9 (6*r*(54*r-1)+1)) : False := by
  let : Fact p.Prime := ⟨hp⟩
  have hb := b_mod_four (c:=6*r) hr (by omega)
  have hp3 : ¬p ∣ 3 := by
    have hd : p ∣ 6*r-1 := by rw [hf,pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    intro he
    rcases (Nat.dvd_prime Nat.prime_three).mp he with h|h
    · exact hp.ne_one h
    · rw [h] at hd
      omega
  have hp9 : ¬p ∣ 9 := by
    rw [show 9=3*3 by decide,hp.dvd_mul]
    exact not_or.mpr ⟨hp3,hp3⟩
  have h₁ : OddFactor p (((54*r:ℕ):ℤ)-(9:ℕ)) := by
    rw [show ((54*r:ℕ):ℤ)-(9:ℕ)=((54*r-9:ℕ):ℤ) by omega]
    apply nat_factor (v:=v) (u:=9*u)
    · rw [show 54*r-9=9*(6*r-1) by omega,hf]
      ring
    · rw [hp.dvd_mul]
      exact not_or.mpr ⟨hp9,hu⟩
  let b := 6*r*(54*r-1)+1
  have hs := (E.reduced p (by omega) ((b+1)/2) (by unfold b; omega) h₁).1
  have he : Even ((b+1)/2) := Nat.even_iff.mpr (by unfold b; omega)
  rw [he.neg_one_pow,one_mul,← neg_one_mul] at hs
  have h9 : IsSquare ((9:ℕ):ZMod p) := by
    refine ⟨3,?_⟩
    norm_num
  exact ZMod.exists_sq_eq_neg_one_iff.mp (IsSquare.of_mul_right
    (by rwa [ne_eq,ZMod.natCast_eq_zero_iff]) hs h9) hp4

private theorem direct_large (hr : r%24=13) (hl : 13 < r) (hp : r.Prime)
    (ha : a%4=1) (hc : c=54 ∨ c=6)
    (E : Strong (54*r) a (c*(54*r-1)+1)) : False := by
  let : Fact r.Prime := ⟨hp⟩
  have hm := degree_mod hr
  have hb := b_mod_four (c:=c) hr (by omega)
  have hn : ¬r ∣ 54 := by
    intro hd
    have he := Nat.eq_of_dvd_of_lt_two_mul (a:=54) (by decide) hd (by omega)
    omega
  have hf : OddFactor r ((54*r:ℕ):ℤ) :=
    nat_factor (u:=54) (v:=0) (by ring) hn
  let n := 54*r*(54*r-1)+a+(c*(54*r-1)+1)
  have hs := (E.full r (by omega) (n/2) (by unfold n; omega) hf).1
  have ho : Odd (n/2) := Nat.odd_iff.mpr (by unfold n; omega)
  have hz : ((54*r-1:ℕ):ZMod r) = -1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,ZMod.natCast_self]
    simp
  rw [ho.neg_one_pow,Nat.cast_add,Nat.cast_mul,hz,Nat.cast_one,
    show (-1:ZMod r)*(1-(c*(-1)+1)) = -c by ring] at hs
  have hj : jacobiSym (-6) r = -1 := by
    rw [jacobiSym.mod_right (-6) (Nat.odd_iff.mpr (by omega : r%2=1))]
    change jacobiSym (-6) (r%24) = -1
    rw [hr]
    norm_num
  have hns : ¬IsSquare (-6:ZMod r) := by
    simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  rcases hc with rfl|rfl
  · have h9 : ((9:ℕ):ZMod r) ≠ 0 := by rw [ne_eq,ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    rw [show -((54:ℕ):ZMod r) = (-6:ZMod r)*((9:ℕ):ZMod r) by norm_num] at hs
    exact hns (IsSquare.of_mul_right h9 hs ⟨3,by norm_num⟩)
  · exact hns (by simpa using hs)

private theorem small_cases (hr : r%24=13) (hp : p.Prime) (hp4 : p%4=3)
    (hf : 6*r-1=p^(2*v+1)*u) (hu : ¬p ∣ u)
    (ha : 1 < a) (hd : a ∣ 54) (E : Strong (54*r) a (54*r*(54*r-1)/a+1)) : False := by
  rcases divisors54 hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · exact nonsquare_mod _ (by omega) (even_class hr (by omega) (by omega)
      (refine_count (c:=27*r) E (by ring) ha.pos))
  · exact reduced_three hr (by omega) (by omega) (by omega)
      (refine_count (c:=18*r) E (by ring) ha.pos)
  · exact nonsquare_mod _ (by omega) (even_class hr (by omega) (by omega)
      (refine_count (c:=9*r) E (by ring) ha.pos))
  · exact reduced_nine hr hp hp4 hf hu (refine_count E (by ring) ha.pos)
  · exact nonsquare_mod _ (by omega) (even_class hr (by omega) (by omega)
      (refine_count (c:=3*r) E (by ring) ha.pos))
  · exact direct_three hr (by omega) (by omega) (by omega)
      (refine_count (c:=2*r) E (by ring) ha.pos)
  · exact nonsquare_mod _ (by omega) (even_class hr (by omega) (by omega)
      (refine_count (c:=r) E (by ring) ha.pos))

private theorem multiple_cases (hr : r%24=13) (hl : 13 < r) (hp : r.Prime)
    (hd : a ∣ 54) (E : Strong (54*r) (a*r) (54*r*(54*r-1)/(a*r)+1)) : False := by
  rcases divisors54 hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact direct_large hr hl hp (by omega) (by omega) (refine_count (c:=54) E (by ring) (by omega))
  · have h := even_class hr (by omega) (by omega) (refine_count (c:=27) E (by ring) (by omega))
    rw [show 54*r-2*r=r*52 by omega] at h
    exact nonsquare_multiple hr hl hp (by decide) (by decide) (by decide) h
  · exact reduced_three hr (by omega) (by omega) (by omega)
      (refine_count (c:=18) E (by ring) (by omega))
  · have h := even_class hr (by omega) (by omega) (refine_count (c:=9) E (by ring) (by omega))
    rw [show 54*r-6*r=r*48 by omega] at h
    exact nonsquare_multiple hr hl hp (by decide) (by decide) (by decide) h
  · exact direct_large hr hl hp (by omega) (by omega) (refine_count (c:=6) E (by ring) (by omega))
  · have h := even_class hr (by omega) (by omega) (refine_count (c:=3) E (by ring) (by omega))
    rw [show 54*r-18*r=r*36 by omega] at h
    exact nonsquare_multiple hr hl hp (by decide) (by decide) (by decide) h
  · exact direct_three hr (by omega) (by omega) (by omega)
      (refine_count (c:=2) E (by ring) (by omega))
  · rw [Nat.mul_div_cancel_left _ (by omega : 0 < 54*r),Nat.sub_add_cancel (by omega)] at E
    exact high hr E

/-- All larger class sizes are excluded by the odd-valuation obstructions. -/
theorem excluded (hr : r%24=13) (hl : 13 < r) (hrp : r.Prime) (hq : (54*r-1).Prime)
    (hp : p.Prime) (hp4 : p%4=3) (hf : 6*r-1=p^(2*v+1)*u) (hu : ¬p ∣ u) :
    NoLarger (54*r) := by
  intro a ha hau hd E
  by_cases hqa : 54*r-1 ∣ a
  · have he := Nat.eq_of_dvd_of_lt_two_mul (by omega : a ≠ 0) hqa (by omega)
    rw [he,Nat.mul_div_cancel _ (by omega : 0 < 54*r-1)] at E
    exact predecessor hr E
  have ha' : a ∣ 54*r := (hq.coprime_iff_not_dvd.mpr hqa).symm.dvd_of_dvd_mul_right hd
  obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp ha'
  rcases (Nat.dvd_prime hrp).mp hy with rfl|rfl
  · rw [mul_one] at ha E
    exact small_cases hr hp hp4 hf hu ha hx E
  · exact multiple_cases hr hl hrp hx E

/-- Throughout the closed square-root interval, the projective-plane
incidence graph attains the maximum for this family of degrees. -/
theorem plateau (hr : r%24=13) (hl : 13 < r) (hrp : r.Prime) (hq : (54*r-1).Prime)
    (hp : p.Prime) (hp4 : p%4=3) (hf : 6*r-1=p^(2*v+1)*u) (hu : ¬p ∣ u) :
    Plateau (54*r) :=
  conclude (by omega) hq.isPrimePow (excluded hr hl hrp hq hp hp4 hf hu)

/-- Degree 14,958. The factorization of 6·277−1 is 11·151. -/
theorem degree14958 : Plateau 14958 :=
  plateau (r:=277) (p:=11) (v:=0) (u:=151)
    (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide)

/-- Here both the main stack at 3 and the quotient stack at 7 use
valuation three, since 6·3373−1 = 7³·59. -/
theorem degree182142 : Plateau 182142 :=
  plateau (r:=3373) (p:=7) (v:=1) (u:=59)
    (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by decide) (by decide) (by decide)

end MooreArithmetic.CubeFamily
