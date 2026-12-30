module
public import Certify
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.NumberTheory.LucasPrimality

/-!
# An odd-degree family at the square-root endpoint

Suppose k = 2^r + 1 = 3p with p prime, r ≥ 7, r ≡ 1 (mod 6)
and r ≢ 1 (mod 7). The full incidence determinant excludes even
class sizes below 2^r, while three stack tests handle the other sizes.
The result uses no assumption on how many such exponents exist.
-/

@[expose] public section
namespace SharpMoore.General.OddFamily

variable {a b k p r : ℕ}

private theorem nonsquare (hkp : k = 3*p) (hp3 : p%3 = 1) : ¬IsSquare k := by
  rintro ⟨x,hx⟩
  have h₃ : 3 ∣ x := by
    have hs : 3 ∣ x*x := by rw [← hx,hkp]; exact dvd_mul_right _ _
    exact (Nat.prime_three.dvd_mul.mp hs).elim id id
  obtain ⟨z,rfl⟩ := h₃
  have : p = 3*(z*z) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    rw [← hkp,hx]
    ring
  omega

private theorem even_exclusion (hkp : k = 3*p) (hp3 : p%3 = 1)
    (ha : 1 < a) (hu : a < k) (ha2 : a%2 = 0)
    (hb : b*a = k*(k-1)+a) (hb2 : b%2 = 1) (E : Tests k a b) : False := by
  have hde : (0 : ℚ) < (k:ℚ)-a := sub_pos.mpr (by exact_mod_cast hu)
  have hk : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  have heg : IsSquare (((k:ℚ)-a)^(b-1) * (k:ℚ)^2) :=
    ((show Even (b-1) from Nat.even_iff.mpr (by omega)).isSquare_pow _).mul
      (even_two.isSquare_pow _)
  have hinc := IsSquare.of_mul_right (by positivity) E.incidence_rat heg
  have hba : b ≤ k*(k-1)+a := by
    rw [← hb]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h₀ : (k*(k-1)+a)%2 = 0 := by rw [← hb,Nat.mul_mod,ha2]; simp
  have ho : Odd (k*(k-1)+a-b) := Nat.odd_iff.mpr (by omega)
  obtain ⟨j,hj⟩ := ho
  rw [hj,pow_succ,mul_comm] at hinc
  have hsq := IsSquare.of_mul_right (by positivity) hinc ((even_two_mul j).isSquare_pow _)
  exact nonsquare hkp hp3 (Rat.isSquare_natCast_iff.mp hsq)

private theorem seven (j : ℕ) : 8^j ≡ 1+7*j [MOD 49] := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ]
    refine (ih.mul_right 8).trans ?_
    unfold Nat.ModEq
    omega

private theorem calc_mod (hr : 7 ≤ r) (hr6 : r%6 = 1) (hr7 : r%7 ≠ 1)
    (hk : k = 2^r+1) (hkp : k = 3*p) :
    17 ≤ k ∧ p%3 = 1 ∧ p%4 = 3 ∧ (k-3)%7 = 0 ∧ (k-3)/7%7 ≠ 0 := by
  have h₀ : 2^7 ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide) hr
  have h₄ : 4 ∣ 2^r := pow_dvd_pow 2 (by omega : 2 ≤ r)
  have h₉ : 2^r ≡ 2 [MOD 9] := by
    rw [show r = 6*(r/6)+1 by omega,pow_succ,pow_mul]
    have h : (2^6:ℕ) ≡ 1 [MOD 9] := by decide
    simpa using (h.pow (r/6)).mul_right 2
  have h₇ : 2^r ≡ (1+7*((r-1)/3))*2 [MOD 49] := by
    conv_lhs => rw [show r = 3*((r-1)/3)+1 by omega,pow_succ,pow_mul]
    exact (seven ((r-1)/3)).mul_right 2
  unfold Nat.ModEq at h₉ h₇
  omega


private theorem reject3 (h : IsSquare (-1:ZMod 3)) : False :=
  reject (by decide) (by decide) h

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem reject7 (h : IsSquare (3:ZMod 7)) : False :=
  reject (by decide) (by decide) h

private theorem three_exclusion (hk : 17 ≤ k) (hk4 : k%4 = 1)
    (hu : (k-3)%7 = 0) (hv : (k-3)/7%7 ≠ 0)
    (hb : b*3 = k*(k-1)+3) (E : Tests k 3 b) : False := by
  have hk0 : (k*(k-1))%4 = 0 := by rw [Nat.mul_mod,show (k-1)%4 = 0 by omega]; simp
  have hh : b+1 = 2*((b+1)/2) := by omega
  have ho : Odd ((b+1)/2) := Nat.odd_iff.mpr (by omega)
  have hpu : (7:ℤ)*((k-3)/7:ℕ) = (k:ℤ)-(3:ℕ) := by omega
  have hne : ((((k-3)/7:ℕ):ℤ):ZMod 7) ≠ 0 := by
    rw [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
    exact hv
  have h := (E.quotient_stack 7 _ _ hh hpu hne).1
  rw [ho.neg_one_pow] at h
  apply reject7
  simpa using h

private theorem maximal_exclusion (hkp : k = 3*p) (hp3 : p%3 = 1) (hp4 : p%4 = 3)
    (E : Tests k k k) : False := by
  have hk0 : (k*(k-1))%4 = 0 := by rw [Nat.mul_mod,show (k-1)%4 = 0 by omega]; simp
  have hh : k*(k-1)+k+k = 2*((k*(k-1)+k+k)/2) := by omega
  have ho : Odd ((k*(k-1)+k+k)/2) := Nat.odd_iff.mpr (by omega)
  have hpu : (3:ℤ)*p = (k:ℤ) := by omega
  have hne : ((p:ℤ):ZMod 3) ≠ 0 := by
    rw [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
    omega
  have h := (E.residue 3 _ _ hh hpu hne).1
  have hk3 : (k:ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by omega)
  rw [ho.neg_one_pow,hk3,sub_zero,mul_one] at h
  exact reject3 h

private theorem predecessor_exclusion (hkp : k = 3*p) (hp3 : p%3 = 1) (hp4 : p%4 = 3)
    (E : Tests k (k-1) (k+1)) : False := by
  have hk0 : (k*(k-1))%4 = 0 := by rw [Nat.mul_mod,show (k-1)%4 = 0 by omega]; simp
  have hh : k*(k-1)+(k-1)+(k+1) = 2*((k*(k-1)+(k-1)+(k+1))/2) := by omega
  have ho : Odd ((k*(k-1)+(k-1)+(k+1))/2) := Nat.odd_iff.mpr (by omega)
  have hpu : (3:ℤ)*p = (k:ℤ) := by omega
  have hne : ((p:ℤ):ZMod 3) ≠ 0 := by
    rw [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_iff_mod_eq_zero]
    omega
  have hk3 : ((k-1:ℕ):ZMod 3) = -1 := by
    rw [← ZMod.natCast_mod,show (k-1)%3 = 2 by omega]
    decide
  have h := (E.residue 3 _ _ hh hpu hne).2 (by rw [hk3]; decide)
  rw [ho.neg_one_pow,hk3,neg_neg,one_pow,mul_one] at h
  exact reject3 h

private theorem prime_exclusion (hkp : k = 3*p) (hp3 : p%3 = 1) (hp4 : p%4 = 3)
    (hb : b = 3*(k-1)+1) (E : Tests k p b) : False := by
  have hk0 : (k*(k-1))%4 = 0 := by rw [Nat.mul_mod,show (k-1)%4 = 0 by omega]; simp
  have hh : k*(k-1)+p+b = 2*((k*(k-1)+p+b)/2) := by omega
  have he : Even ((k*(k-1)+p+b)/2) := Nat.even_iff.mpr (by omega)
  have ho : Odd b := Nat.odd_iff.mpr (by omega)
  have hpu : (3:ℤ)*p = (k:ℤ) := by omega
  have hpc : (p:ZMod 3) = 1 := by rw [← ZMod.natCast_mod,hp3,Nat.cast_one]
  have hne : ((p:ℤ):ZMod 3) ≠ 0 := by rw [Int.cast_natCast,hpc]; decide
  have h := (E.residue 3 _ _ hh hpu hne).2 (by rw [hpc]; decide)
  rw [he.neg_one_pow,hpc,ho.neg_one_pow,one_mul] at h
  exact reject3 h


/-- All nontrivial class sizes are excluded in this odd-degree family. -/
theorem excluded (hr : 7 ≤ r) (hr6 : r%6 = 1) (hr7 : r%7 ≠ 1)
    (hk : k = 2^r+1) (hkp : k = 3*p) (hp : p.Prime) : Eliminated k := by
  obtain ⟨hsize,hp3,hp4,hu,hv⟩ := calc_mod hr hr6 hr7 hk hkp
  have hq : k-1 = 2^r := by omega
  intro a ha hau hd E
  let c := k*(k-1)/a
  have hc : a*c = k*(k-1) := Nat.mul_div_cancel' hd
  have hb : (c+1)*a = k*(k-1)+a := by rw [add_mul,mul_comm c,hc,one_mul]
  by_cases ha2 : a%2 = 0
  · by_cases hc2 : c%2 = 0
    · exact even_exclusion hkp hp3 ha (by omega) ha2 hb (by omega) E
    have hco : Odd c := Nat.odd_iff.mpr (by omega)
    have hcop : (k-1).Coprime c := by
      rw [hq]
      exact (Nat.coprime_two_left.mpr hco).pow_left r
    have hd' : k-1 ∣ a := hcop.dvd_of_dvd_mul_right (by rw [hc]; exact dvd_mul_left _ _)
    have he : a = k-1 := Nat.eq_of_dvd_of_lt_two_mul (by omega) hd' (by omega)
    rw [he,Nat.mul_div_cancel _ (by omega : 0 < k-1)] at E
    exact predecessor_exclusion hkp hp3 hp4 E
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
    exact prime_exclusion hkp hp3 hp4 he' E
  · rw [h,Nat.mul_div_cancel_left _ (by omega : 0 < k),
      Nat.sub_add_cancel (by omega : 1 ≤ k)] at E
    exact maximal_exclusion hkp hp3 hp4 E

/-- The exact maximum holds throughout the closed square-root interval. -/
theorem plateau (hr : 7 ≤ r) (hr6 : r%6 = 1) (hr7 : r%7 ≠ 1)
    (hk : k = 2^r+1) (hkp : k = 3*p) (hp : p.Prime) : Plateau k := by
  have hsize := (calc_mod hr hr6 hr7 hk hkp).1
  apply complete_plateau hsize _ (excluded hr hr6 hr7 hk hkp hp)
  rw [show k-1 = 2^r by omega]
  exact Nat.prime_two.isPrimePow.pow (by omega)

theorem degree129 : Plateau 129 :=
  plateau (r := 7) (p := 43) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by norm_num)

theorem degree8193 : Plateau 8193 :=
  plateau (r := 13) (p := 2731) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by norm_num)

theorem degree524289 : Plateau 524289 :=
  plateau (r := 19) (p := 174763) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by norm_num)

/-- A Lucas certificate avoids trial division for the largest prime here. -/
private theorem prime715827883 : Nat.Prime 715827883 := by
  apply lucas_primality 715827883 5
  · change (5 : ZMod 715827883)^715827882 = 1
    reduce_mod_char
  intro t ht hd
  rw [show 715827883-1 = 2*3*7*11*31*151*331 by decide] at hd
  simp only [ht.dvd_mul] at hd
  have hc : t = 2 ∨ t = 3 ∨ t = 7 ∨ t = 11 ∨ t = 31 ∨ t = 151 ∨ t = 331 := by
    have h2 := ht.ne_one
    simp only [Nat.dvd_prime (show Nat.Prime 2 by norm_num),
      Nat.dvd_prime (show Nat.Prime 3 by norm_num),
      Nat.dvd_prime (show Nat.Prime 7 by norm_num),
      Nat.dvd_prime (show Nat.Prime 11 by norm_num),
      Nat.dvd_prime (show Nat.Prime 31 by norm_num),
      Nat.dvd_prime (show Nat.Prime 151 by norm_num),
      Nat.dvd_prime (show Nat.Prime 331 by norm_num)] at hd
    tauto
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> reduce_mod_char <;> decide

theorem degree2147483649 : Plateau 2147483649 :=
  plateau (r := 31) (p := 715827883) (by decide) (by decide) (by decide)
    (by decide) (by decide) prime715827883

end SharpMoore.General.OddFamily

