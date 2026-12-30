module

public import OddFamily
import all OddFamily

/-!
# Extending the odd family to exponents including 43

For r ≡ 1 mod 7, the original modulus 7 need not divide k-3 exactly once.
Instead use 127 = 2^7-1. Reduction modulo 127² shows that the new test
works if r ≢ 1 mod 127. Together the two tests require only r ≢ 1 mod 889.
The private import reuses the unchanged class-size exclusions from OddFamily.
-/

@[expose] public section
namespace SharpMoore.General.OddExtra

variable {b k p r : ℕ}

private theorem power_127 (j : ℕ) : 128^j ≡ 1+127*j [MOD 16129] := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    refine (ih.mul_right 128).trans ?_
    unfold Nat.ModEq
    omega

private theorem calc_mod (hr : 7 ≤ r) (hr6 : r%6 = 1)
    (hr7 : r%7 = 1) (hr127 : r%127 ≠ 1) (hk : k = 2^r+1) (hkp : k = 3*p) :
    17 ≤ k ∧ p%3 = 1 ∧ p%4 = 3 ∧ (k-3)%127 = 0 ∧ (k-3)/127%127 ≠ 0 := by
  have h₀ : 2^7 ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide) hr
  have h₄ : 4 ∣ 2^r := pow_dvd_pow 2 (by omega : 2 ≤ r)
  have h₉ : 2^r ≡ 2 [MOD 9] := by
    rw [show r = 6*(r/6)+1 by omega,pow_succ,pow_mul]
    have h : (2^6:ℕ) ≡ 1 [MOD 9] := by decide
    simpa using (h.pow (r/6)).mul_right 2
  have hm : 2^r ≡ (1+127*((r-1)/7))*2 [MOD 16129] := by
    conv_lhs => rw [show r = 7*((r-1)/7)+1 by omega,pow_succ,pow_mul]
    exact (power_127 ((r-1)/7)).mul_right 2
  unfold Nat.ModEq at h₉
  refine ⟨by omega,by omega,by omega,?_⟩
  let t := (r-1)/7
  have hd : k-3 ≡ 127*(t*2) [MOD 127*127] := by
    apply Nat.ModEq.add_left_cancel' 2
    rw [show 2+(k-3) = 2^r by omega, show 2+127*(t*2) = (1+127*t)*2 by ring]
    exact hm
  have hu : 127 ∣ k-3 := (hd.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
  refine ⟨Nat.dvd_iff_mod_eq_zero.mp hu,?_⟩
  have hq : (k-3)/127 ≡ t*2 [MOD 127] := by
    apply Nat.ModEq.mul_left_cancel' (by decide : (127:ℕ) ≠ 0)
    rwa [Nat.mul_div_cancel' hu]
  intro hz
  have ht : 127 ∣ t*2 := Nat.dvd_iff_mod_eq_zero.mpr ((show t*2%127 = (k-3)/127%127 from hq.symm).trans hz)
  have ht' := (show Nat.Prime 127 by decide).dvd_mul.mp ht
  have he : r = 7*t+1 := by unfold t; omega
  rcases (ht'.resolve_right (by decide)) with ⟨x,hx⟩
  apply hr127
  rw [he,hx,show 7*(127*x)+1 = 127*(7*x)+1 by ring]
  exact Nat.ModEq.modulus_mul_add

local instance : Fact (Nat.Prime 127) := ⟨by decide⟩

private theorem reject127 (h : IsSquare (3:ZMod 127)) : False :=
  reject (by decide) (by decide) h

private theorem three_exclusion (hk : 17 ≤ k) (hk4 : k%4 = 1)
    (hu : (k-3)%127 = 0) (hv : (k-3)/127%127 ≠ 0)
    (hb : b*3 = k*(k-1)+3) (E : Tests k 3 b) : False := by
  have hk0 : (k*(k-1))%4 = 0 := by rw [Nat.mul_mod,show (k-1)%4 = 0 by omega]; simp
  have hh : b+1 = 2*((b+1)/2) := by omega
  have ho : Odd ((b+1)/2) := Nat.odd_iff.mpr (by omega)
  have hpu : (127:ℤ)*((k-3)/127:ℕ) = (k:ℤ)-(3:ℕ) := by omega
  have hne : ((((k-3)/127:ℕ):ℤ):ZMod 127) ≠ 0 := by
    rw [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
    exact hv
  have h := (E.quotient_stack 127 _ _ hh hpu hne).1
  rw [ho.neg_one_pow] at h
  apply reject127
  simpa using h

/-- Only the simultaneous exceptional residue for 7 and 127 remains. -/
theorem excluded (hr : 7 ≤ r) (hr6 : r%6 = 1) (hr889 : r%889 ≠ 1)
    (hk : k = 2^r+1) (hkp : k = 3*p) (hp : p.Prime) : Eliminated k := by
  by_cases hr7 : r%7 = 1
  case neg => exact OddFamily.excluded hr hr6 hr7 hk hkp hp
  have hr127 : r%127 ≠ 1 := fun h =>
    hr889 ((Nat.modEq_and_modEq_iff_modEq_mul (a := r) (b := 1)
      (by decide : (7:ℕ).Coprime 127)).mp ⟨hr7,h⟩)
  obtain ⟨hsize,hp3,hp4,hu,hv⟩ := calc_mod hr hr6 hr7 hr127 hk hkp
  have hq : k-1 = 2^r := by omega
  intro a ha hau hd E
  let c := k*(k-1)/a
  have hc : a*c = k*(k-1) := Nat.mul_div_cancel' hd
  have hb : (c+1)*a = k*(k-1)+a := by rw [add_mul,mul_comm c,hc,one_mul]
  by_cases ha2 : a%2 = 0
  · by_cases hc2 : c%2 = 0
    · exact OddFamily.even_exclusion hkp hp3 ha (by omega) ha2 hb (by omega) E
    have hco : Odd c := Nat.odd_iff.mpr (by omega)
    have hcop : (k-1).Coprime c := by
      rw [hq]
      exact (Nat.coprime_two_left.mpr hco).pow_left r
    have hd' : k-1 ∣ a := hcop.dvd_of_dvd_mul_right (by rw [hc]; exact dvd_mul_left _ _)
    have he : a = k-1 := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd' (by omega)
    rw [he,Nat.mul_div_cancel _ (by omega : 0 < k-1)] at E
    exact OddFamily.predecessor_exclusion hkp hp3 hp4 E
  have hao : Odd a := Nat.odd_iff.mpr (by omega)
  have hcop : a.Coprime (k-1) := by
    rw [hq]
    exact (Nat.coprime_two_right.mpr hao).pow_right r
  have hd' : a ∣ 3*p := hkp ▸ hcop.dvd_of_dvd_mul_right hd
  obtain ⟨x,y,hx,hy,he⟩ := Nat.dvd_mul.mp hd'
  have hcases : a = 3 ∨ a = p ∨ a = k := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hx with rfl|rfl <;>
      rcases (Nat.dvd_prime hp).mp hy with rfl|rfl <;> omega
  rcases hcases with rfl|rfl|h
  · exact three_exclusion hsize (by omega) hu hv hb E
  · have he' : c+1 = 3*(k-1)+1 := by
      apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < a)
      rw [hb,hkp]
      ring
    exact OddFamily.prime_exclusion hkp hp3 hp4 he' E
  · rw [h,Nat.mul_div_cancel_left _ (by omega : 0 < k),
      Nat.sub_add_cancel (by omega : 1 ≤ k)] at E
    exact OddFamily.maximal_exclusion hkp hp3 hp4 E

/-- The enlarged parameter family, with both endpoints included. -/
theorem plateau (hr : 7 ≤ r) (hr6 : r%6 = 1) (hr889 : r%889 ≠ 1)
    (hk : k = 2^r+1) (hkp : k = 3*p) (hp : p.Prime) : Plateau k := by
  have h₀ : 2^7 ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide) hr
  apply complete_plateau (by omega) _ (excluded hr hr6 hr889 hk hkp hp)
  rw [show k-1 = 2^r by omega]
  exact Nat.prime_two.isPrimePow.pow (by omega)

/-- A Lucas certificate with primitive-root witness 3. -/
theorem prime2932031007403 : Nat.Prime 2932031007403 := by
  apply lucas_primality 2932031007403 3
  · change (3 : ZMod 2932031007403)^2932031007402 = 1
    reduce_mod_char
  intro t ht hd
  rw [show 2932031007403-1 = 2*3*7*7*43*127*337*5419 by decide] at hd
  simp only [ht.dvd_mul] at hd
  simp only [Nat.dvd_prime (show Nat.Prime 2 by norm_num),
    Nat.dvd_prime (show Nat.Prime 3 by norm_num),
    Nat.dvd_prime (show Nat.Prime 7 by norm_num),
    Nat.dvd_prime (show Nat.Prime 43 by norm_num),
    Nat.dvd_prime (show Nat.Prime 127 by norm_num),
    Nat.dvd_prime (show Nat.Prime 337 by norm_num),
    Nat.dvd_prime (show Nat.Prime 5419 by norm_num),ht.ne_one,false_or,or_assoc,or_self_left] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

/-- The first exponent admitted by the new branch is 43. -/
theorem degree8796093022209 : Plateau 8796093022209 :=
  plateau (r := 43) (p := 2932031007403) (by decide) (by decide) (by decide)
    (by decide) (by decide) prime2932031007403

end SharpMoore.General.OddExtra
