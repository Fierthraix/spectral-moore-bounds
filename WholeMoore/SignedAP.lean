module

public import PlusResidues

/-!
# A prime progression detecting every signed nonsquare

After removing a square factor, use the odd progressions for the two
possible signs. For an even squarefree part ±2e take primes congruent
to 5 modulo 8 and 1 modulo the odd part e. At these primes the sign
and e are squares and 2 is a nonsquare.
-/

@[expose] public section
namespace MooreDensity

private theorem twice_odd_ap {e : ℕ} (he : Odd e) :
    ∃ d b : ℕ, 0 < d ∧ b.Coprime d ∧ ∀ p : ℕ, p.Prime → p ≡ b [MOD d] →
      ¬IsSquare ((↑(2*e:ℕ)):ZMod p) ∧ ¬IsSquare (-(↑(2*e:ℕ)):ZMod p) := by
  have hc : Nat.Coprime 8 e := (Nat.coprime_two_left.mpr he).pow_left 3
  obtain ⟨b,hb₈,hbe⟩ := Nat.chineseRemainder hc 5 1
  refine ⟨8*e,b,Nat.mul_pos (by decide) he.pos,Nat.Coprime.mul_right ?_ ?_,?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one,hb₈.gcd_eq]
    decide
  · rw [Nat.coprime_iff_gcd_eq_one,hbe.gcd_eq]
    simp
  intro p hp hb
  have hp₈ : p%8=5 := (hb.of_dvd (dvd_mul_right 8 e)).trans hb₈
  have hp₄ : p%4=1 := by omega
  have hp' : Odd p := Nat.odd_iff.mpr (by omega)
  have hpe : p ≡ 1 [MOD e] := (hb.of_dvd (dvd_mul_left e 8)).trans hbe
  have hj : jacobiSym e p = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' he hp₄,
      jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hpe),Int.natCast_one,
      jacobiSym.one_left]
  have hpos : jacobiSym (↑(2*e:ℕ)) p = -1 := by
    rw [Int.natCast_mul,Nat.cast_ofNat,jacobiSym.mul_left,hj,mul_one,
      jacobiSym.at_two hp',ZMod.χ₈_nat_eq_if_mod_eight,Nat.odd_iff.mp hp',hp₈]
    decide
  have hneg : jacobiSym (-(↑(2*e:ℕ):ℤ)) p = -1 := by
    rw [jacobiSym.neg _ hp',hpos,ZMod.χ₄_nat_eq_if_mod_four,Nat.odd_iff.mp hp',hp₄]
    decide
  exact ⟨by simpa only [Int.cast_natCast] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hpos,
    by simpa only [Int.cast_neg, Int.cast_natCast] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hneg⟩

private theorem signed_sqfree_ap {n : ℕ} {a : ℤ} (hf : Squarefree n)
    (ha : a = n ∨ a = -(n:ℤ)) (hn : ¬IsSquare a) :
    ∃ d b : ℕ, 0 < d ∧ b.Coprime d ∧ ∀ p : ℕ, p.Prime → p ≡ b [MOD d] →
      n < p → ¬IsSquare (a:ZMod p) := by
  rcases Nat.even_or_odd n with he|ho
  · obtain ⟨e,rfl⟩ := even_iff_two_dvd.mp he
    have he' := Nat.coprime_two_left.mp (Nat.coprime_of_squarefree_mul hf)
    obtain ⟨d,b,hd,hb,h⟩ := twice_odd_ap he'
    refine ⟨d,b,hd,hb,fun p hp hpb _ => ?_⟩
    rcases ha with h₁|h₁
    · rw [h₁,Int.cast_natCast]
      exact (h p hp hpb).1
    · rw [h₁,Int.cast_neg,Int.cast_natCast]
      exact (h p hp hpb).2
  rcases ha with h₁|h₁
  · have hx : ¬IsSquare n := by
      rintro ⟨r,hr⟩
      apply hn
      exact ⟨r,by rw [h₁,hr,Int.natCast_mul]⟩
    rw [h₁]
    simpa only [Int.cast_natCast] using plus_progression ho hx
  · have h4 : 0 < 4*n := Nat.mul_pos (by decide) ho.pos
    refine ⟨4*n,4*n-1,h4,(Nat.coprime_self_sub_left h4).mpr (Nat.coprime_one_left _),?_⟩
    intro p hp hpb _
    let : Fact p.Prime := ⟨hp⟩
    rw [h₁,Int.cast_neg,Int.cast_natCast]
    exact minus_progression ho hpb

theorem signed_progression {z : ℤ} (hn : ¬ IsSquare z) :
    ∃ d b M : ℕ, 0 < d ∧ b.Coprime d ∧ ∀ p : ℕ, p.Prime → p ≡ b [MOD d] →
      M < p → ¬IsSquare (z:ZMod p) := by
  obtain ⟨r,n,he,hf⟩ := exists_sq_mul_squarefree z.natAbs
  have hz : ∃ a : ℤ, (a = n ∨ a = -(n:ℤ)) ∧ z = a * (r:ℤ)^2 := by
    rcases Int.natAbs_eq z with h|h
    · refine ⟨n,Or.inl rfl,?_⟩
      rw [← he,Int.natCast_mul,Int.natCast_pow,mul_comm] at h
      exact h
    · refine ⟨-(n:ℤ),Or.inr rfl,?_⟩
      rw [← he,Int.natCast_mul,Int.natCast_pow,mul_comm,← neg_mul] at h
      exact h
  obtain ⟨a,ha,hz⟩ := hz
  have hr : 0 < r := by
    by_contra! h
    apply hn
    rw [hz,show r=0 by omega]
    simp
  have hna : ¬IsSquare a := fun h => hn (hz.symm ▸ h.mul (even_two.isSquare_pow (r:ℤ)))
  obtain ⟨d,b,hd,hb,h⟩ := signed_sqfree_ap hf ha hna
  refine ⟨d,b,max n r,hd,hb,?_⟩
  intro p hp hpb hM hs
  let : Fact p.Prime := ⟨hp⟩
  have hrp : (r:ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hr (by omega)
  rw [hz,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at hs
  exact h p hp hpb (by omega) (IsSquare.of_mul_right (pow_ne_zero 2 hrp) hs
    (even_two.isSquare_pow _))

end MooreDensity

