module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Nat.Squarefree

/-!
# Fixed prime progressions detecting odd nonsquares

For a positive odd nonsquare, choose a nonsquare modulo one prime
in its squarefree part and 1 at all remaining factors and modulo 4.
Quadratic reciprocity gives the required progression of primes.
-/

@[expose] public section
namespace MooreDensity

private theorem jacobi_negative {d : ℕ} (hd : Odd d) (hf : Squarefree d) (hne : d ≠ 1) :
    ∃ b : ℕ, b.Coprime d ∧ jacobiSym b d = -1 := by
  obtain ⟨ℓ,hℓ,hdiv⟩ := Nat.exists_prime_and_dvd hne
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hodd := hd.ne_two_of_dvd_nat hdiv
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare
    (show ringChar (ZMod ℓ) ≠ 2 by rw [ZMod.ringChar_zmod_n]; exact hodd)
  have ha' : a ≠ 0 := by rintro rfl; exact ha IsSquare.zero
  have hac : a.val.Coprime ℓ := by
    rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    exact isUnit_iff_ne_zero.mpr ha'
  obtain ⟨r,rfl⟩ := hdiv
  obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder (Nat.coprime_of_squarefree_mul hf) a.val 1
  refine ⟨b, Nat.Coprime.mul_right ?_ ?_, ?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one,hb.gcd_eq]
    exact hac
  · rw [Nat.coprime_iff_gcd_eq_one,hb'.gcd_eq]
    simp
  · have hr : r ≠ 0 := by
      rintro rfl
      have := hd.pos
      simp at this
    have hbℓ : jacobiSym b ℓ = -1 := by
      apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
      rw [Int.cast_natCast,(ZMod.natCast_eq_natCast_iff _ _ _).mpr hb,ZMod.natCast_zmod_val]
      exact ha
    have hr' : (b:ℤ) ≡ 1 [ZMOD (r:ℤ)] := by exact_mod_cast Int.natCast_modEq_iff.mpr hb'
    rw [jacobiSym.mul_right' _ hℓ.ne_zero hr,hbℓ,jacobiSym.mod_left' hr',
      jacobiSym.one_left,mul_one]

theorem plus_progression {x : ℕ} (hx : Odd x) (hn : ¬IsSquare x) :
    ∃ d b : ℕ, 0 < d ∧ b.Coprime d ∧
      ∀ p : ℕ, p.Prime → p ≡ b [MOD d] → x < p → ¬IsSquare (x:ZMod p) := by
  obtain ⟨r,d,he,hf⟩ := exists_sq_mul_squarefree x
  have hd : Odd d := hx.of_dvd_nat ⟨r^2,he.symm.trans (mul_comm _ _)⟩
  have hne : d ≠ 1 := by
    rintro rfl
    rw [mul_one,sq] at he
    exact hn ⟨r,he.symm⟩
  obtain ⟨b,hb,hj⟩ := jacobi_negative hd hf hne
  have hc : Nat.Coprime 4 d := (Nat.coprime_two_left.mpr hd).pow_left 2
  obtain ⟨c,hc4,hcd⟩ := Nat.chineseRemainder hc 1 b
  refine ⟨4*d,c,Nat.mul_pos (by decide) hd.pos,Nat.Coprime.mul_right ?_ ?_,?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one,hc4.gcd_eq]; simp
  · rw [Nat.coprime_iff_gcd_eq_one,hcd.gcd_eq]; exact hb
  intro p hp hcp hpx hsq
  let _ : Fact p.Prime := ⟨hp⟩
  have hp4 : p%4=1 := (hcp.of_dvd (dvd_mul_right 4 d)).trans hc4
  have hpd : p ≡ b [MOD d] := (hcp.of_dvd (dvd_mul_left d 4)).trans hcd
  have hj' : jacobiSym d p = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hd hp4,
      jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hpd)]
    exact hj
  have hr : (r:ZMod p)^2 ≠ 0 := by
    rw [← Nat.cast_pow,ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun h => Nat.not_dvd_of_pos_of_lt hx.pos hpx (dvd_trans h ⟨d,he.symm⟩)
  rw [← he,Nat.cast_mul,Nat.cast_pow,mul_comm] at hsq
  have hbad := ZMod.nonsquare_of_jacobiSym_eq_neg_one hj'
  rw [Int.cast_natCast] at hbad
  exact hbad (IsSquare.of_mul_right hr hsq (even_two.isSquare_pow _))

theorem minus_progression {x p : ℕ} [Fact p.Prime] (hx : Odd x)
    (hc : p ≡ 4*x-1 [MOD 4*x]) : ¬IsSquare (-(x:ZMod p)) := by
  have hp : p%4=3 := by
    have h := hc.of_dvd (dvd_mul_right 4 x)
    have := hx.pos
    unfold Nat.ModEq at h
    omega
  have hp' : Odd p := Nat.odd_iff.mpr (by omega)
  have hx' := Nat.odd_iff.mp hx
  have hpx : jacobiSym p x = jacobiSym (-1) x := by
    apply jacobiSym.mod_left'
    have h := (hc.add_right 1).of_dvd (dvd_mul_left x 4)
    rw [Nat.sub_add_cancel (by have := hx.pos; omega)] at h
    have hd : x ∣ p+1 := Nat.modEq_zero_iff_dvd.mp
      (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)))
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add]
    exact_mod_cast hd
  have h1 : jacobiSym x p = 1 := by
    rcases (show x%4=1 ∨ x%4=3 by omega) with h|h
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four h hp', hpx,
        jacobiSym.at_neg_one hx, ZMod.χ₄_nat_eq_if_mod_four,hx',h]
      decide
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four h hp, hpx,
        jacobiSym.at_neg_one hx, ZMod.χ₄_nat_eq_if_mod_four,hx',h]
      decide
  have hn : jacobiSym (-(x:ℤ)) p = -1 := by
    rw [jacobiSym.neg _ hp',h1,ZMod.χ₄_nat_eq_if_mod_four,Nat.odd_iff.mp hp',hp]
    decide
  simpa only [Int.cast_neg,Int.cast_natCast] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hn

end MooreDensity
