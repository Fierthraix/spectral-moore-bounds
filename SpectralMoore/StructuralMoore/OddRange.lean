module

public import StrongTests
public import PlusFactor
/-!
# A proper-divisor restriction for all odd exponents at least five
-/

@[expose] public section
namespace MooreArithmetic
noncomputable section
open Matrix SharpMoore SharpMoore.General


variable {r k a b p u v : ℕ}

theorem factor_ne_square (hp : Nat.Prime p) (hf : k = p^(2*v+1)*u) (hu : ¬p ∣ u) :
    ¬ IsSquare k := by
  rintro ⟨x,hx⟩
  have un : u ≠ 0 := fun h => hu (by rw [h]; simp)
  have hk : k ≠ 0 := by rw [hf]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) un
  have xn : x ≠ 0 := fun h => hk (by rw [hx,h,mul_zero])
  have e := congrArg (fun t : ℕ => t.factorization p) (hx.symm.trans hf)
  simp only [Nat.factorization_mul xn xn,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) un,
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,Nat.Prime.factorization_self hp,
    Nat.factorization_eq_zero_of_not_dvd hu,smul_eq_mul,mul_one] at e
  omega

theorem even_order_test (ha : 1 < a) (hu : a < k) (ha2 : a%2 = 0)
    (hb : b*a = k*(k-1)+a) (hb2 : b%2 = 1) (E : Strong k a b) : IsSquare k := by
  have hde : (0 : ℚ) < (k:ℚ)-a := sub_pos.mpr (by exact_mod_cast hu)
  have hk : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have hsq : IsSquare (((k:ℚ)-a)^(b-1) * (k:ℚ)^2) :=
    ((show Even (b-1) from Nat.even_iff.mpr (by omega)).isSquare_pow _).mul
      (even_two.isSquare_pow _)
  have hi := IsSquare.of_mul_right (by positivity) E.incidence_rat hsq
  have hle : b ≤ k*(k-1)+a := by rw [← hb]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h₀ : (k*(k-1)+a)%2 = 0 := by rw [← hb,Nat.mul_mod,ha2]; simp
  obtain ⟨j,hj⟩ := (show Odd (k*(k-1)+a-b) from Nat.odd_iff.mpr (by omega))
  rw [hj,pow_succ,mul_comm] at hi
  exact Rat.isSquare_natCast_iff.mp
    (IsSquare.of_mul_right (by positivity) hi ((even_two_mul j).isSquare_pow _))

theorem odd_residues (E : Strong k a b) (hk : k%4=1) (hb : b%4=1) (ha : Odd a)
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hf : OddFactor p k) :
    let s := if a%4=1 then (1:ZMod p) else -1
    IsSquare (s * ((b:ZMod p)-1)) ∧ ((a:ZMod p) ≠ 0 → IsSquare (s * a)) := by
  have h₀ : (k*(k-1))%4=0 := by rw [Nat.mul_mod,show (k-1)%4=0 by omega]; simp
  have ha' := Nat.odd_iff.mp ha
  let t := k*(k-1)+a+b
  have h := E.full p hp (t/2) (by unfold t;omega) hf
  obtain ⟨u,hu⟩ := (Nat.odd_iff.mpr (by omega : b%2=1))
  have hodd (z : ZMod p) (hz : z ≠ 0) (c : ZMod p) (hs : IsSquare (c*z^b)) :
      IsSquare (c*z) := by
    rw [hu,pow_succ',← mul_assoc] at hs
    exact IsSquare.of_mul_right (pow_ne_zero _ hz) hs ((even_two_mul u).isSquare_pow _)
  dsimp only
  split
  next h1 =>
    have he : Odd (t/2) := Nat.odd_iff.mpr (by unfold t;omega)
    rw [he.neg_one_pow] at h
    constructor
    · simpa [neg_sub] using h.1
    · intro hn
      simpa using hodd _ (neg_ne_zero.mpr hn) _ (h.2 hn)
  next h1 =>
    have he : Even (t/2) := Nat.even_iff.mpr (by unfold t;omega)
    rw [he.neg_one_pow] at h
    constructor
    · simpa [neg_sub] using h.1
    · intro hn
      simpa using hodd _ (neg_ne_zero.mpr hn) _ (h.2 hn)

theorem exclude_three (hr : 4 ≤ r) (hk : k=2^r+1) (hb : b%4=1)
    (E : Strong k 3 b) : False := by
  obtain ⟨p,u,v,hp,h2,hn,hf,hu⟩ := mersenne_nonsquare_three hr
  let : Fact p.Prime := ⟨hp⟩
  have he : OddFactor p ((k:ℤ)-(3:ℕ)) := by
    have h₀ : 2^4 ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide) hr
    rw [show (k:ℤ)-(3:ℕ) = ((2^r-2:ℕ):ℤ) by omega]
    exact nat_factor hf hu
  have hs := (E.reduced p h2 ((b+1)/2) (by omega) he).1
  have hodd : Odd ((b+1)/2) := Nat.odd_iff.mpr (by omega)
  rw [hodd.neg_one_pow] at hs
  exact hn (by simpa using hs)

theorem two_power_info (hr : 5 ≤ r) (hk : k=2^r+1) : 17 ≤ k ∧ k%4=1 := by
  have h : 2^5 ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide) hr
  have : 4 ∣ 2^r := pow_dvd_pow 2 (by omega : 2 ≤ r)
  omega

theorem proper_classes (hr : 5 ≤ r) (ho : Odd r) (hk : k=2^r+1)
    (ha : 1 < a) (hu : a ≤ k) (hd : a ∣ k*(k-1))
    (E : Strong k a (k*(k-1)/a+1)) :
    3 < a ∧ a < k ∧ a ∣ k ∧ Odd a ∧ (k*(k-1)/a+1)%4=1 := by
  obtain ⟨hk17,hk4⟩ := two_power_info hr hk
  obtain ⟨p,u,v,hp,h2,_,hns,hf,hn⟩ := plus_factor hr ho
  let : Fact p.Prime := ⟨hp⟩
  rw [← hk] at hf
  have h₀ := nat_factor hf hn
  have hpk : (k:ZMod p) = 0 := by rw [hf]; simp
  have hkm : ((k-1:ℕ) : ZMod p) = -1 := by rw [Nat.cast_sub (by omega),hpk];simp
  have he : a < k := by
    by_contra! h
    have e := le_antisymm hu h
    rw [e,Nat.mul_div_cancel_left _ (by omega : 0 < k),Nat.sub_add_cancel (by omega)] at E
    have ht := (odd_residues E hk4 hk4 (Nat.odd_iff.mpr (by omega)) p h2 h₀).1
    exact hns (by simpa [hk4,hpk] using ht)
  have hpow : k-1=2^r := by omega
  let c := k*(k-1)/a
  have hc : a*c = k*(k-1) := Nat.mul_div_cancel' hd
  have hb : (c+1)*a = k*(k-1)+a := by rw [add_mul,mul_comm c,hc,one_mul]
  have hao : Odd a := by
    by_contra h
    have hae := Nat.odd_iff.not.mp h
    by_cases hc2 : c%2=0
    · exact factor_ne_square hp hf hn (even_order_test ha he (by omega) hb (by omega) E)
    have hco : Odd c := Nat.odd_iff.mpr (by omega)
    have ht : (k-1).Coprime c := by rw [hpow]; exact (Nat.coprime_two_left.mpr hco).pow_left r
    have hd' : k-1 ∣ a := ht.dvd_of_dvd_mul_right (by rw [hc]; exact dvd_mul_left _ _)
    have h₁ : a = k-1 := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd' (by omega)
    rw [h₁,Nat.mul_div_cancel _ (by omega : 0 < k-1)] at E
    let t := k*(k-1)+(k-1)+(k+1)
    have hm : (k*(k-1))%4=0 := by rw [Nat.mul_mod,show (k-1)%4=0 by omega]; simp
    have ho' : Odd (t/2) := Nat.odd_iff.mpr (by unfold t;omega)
    have hs := (E.full p h2 (t/2) (by unfold t;omega) h₀).2 (by rw [hkm]; simp)
    exact hns (by simpa [ho'.neg_one_pow,hkm] using hs)
  have ht : a.Coprime (k-1) := by rw [hpow]; exact (Nat.coprime_two_right.mpr hao).pow_right r
  have hd' := ht.dvd_of_dvd_mul_right hd
  have hc4 : (c+1)%4=1 := by
    unfold c
    rw [mul_comm k, Nat.mul_div_assoc _ hd']
    have hm : ((k-1)*(k/a))%4=0 := by rw [Nat.mul_mod,show (k-1)%4=0 by omega]; simp
    omega
  have h₃ : a ≠ 3 := by
    rintro rfl
    exact exclude_three (by omega) hk hc4 E
  exact ⟨by have := Nat.odd_iff.mp hao; omega,he,hd',hao,hc4⟩

end
end MooreArithmetic

