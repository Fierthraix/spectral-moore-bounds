module

public import Certify
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

@[expose] public section
namespace SharpMoore.General

theorem strip_square {x y : ℚ} {n : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hn : Odd n) (h : IsSquare (x^n * y^2)) : IsSquare x := by
  obtain ⟨m,rfl⟩ := hn
  have h' : IsSquare (x * (x^m*y)^2) := by
    rw [show x * (x^m*y)^2 = x^(2*m+1)*y^2 by rw [pow_succ x (2*m),mul_comm 2 m,pow_mul,mul_pow]; ring]
    exact h
  obtain ⟨u,hu⟩ := h'
  refine ⟨u/(x^m*y),?_⟩
  rw [div_mul_div_comm,← sq (x^m*y)]
  exact (eq_div_iff (by positivity)).mpr hu

theorem paired_divisors {p a : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime (2*p-1))
    (ha : 1 < a) (hu : a ≤ 2*p) (hd : a ∣ (2*p)*(2*p-1)) :
    a = 2 ∨ a = p ∨ a = 2*p-1 ∨ a = 2*p := by
  have h := hp.two_le
  obtain ⟨t,u,ht,hu',rfl⟩ := Nat.dvd_mul.mp hd
  rcases (Nat.dvd_prime hq).mp hu' with rfl | rfl
  · obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp ht
    rcases (Nat.dvd_prime Nat.prime_two).mp hx with rfl | rfl <;>
      rcases (Nat.dvd_prime hp).mp hy with rfl | rfl <;> simp_all
  · exact Or.inr (Or.inr (Or.inl (Nat.eq_of_dvd_of_lt_two_mul (by omega)
      (dvd_mul_left _ _) (by omega))))

theorem odd_quotient {k a b : ℕ} (ha : a < k) (hb : Odd (b-1)) (D : Tests k a b) :
    IsSquare (k-a) := by
  apply Rat.isSquare_natCast_iff.mp
  rw [Nat.cast_sub ha.le]
  have hh : (a:ℚ) < k := by exact_mod_cast ha
  exact strip_square (by linarith) (by exact_mod_cast (show k ≠ 0 by omega)) hb D.quotient_rat

theorem paired_prime {p : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime (2*p-1))
    (hp' : 9 ≤ p) (hc : p % 8 = 3) (hs : ¬IsSquare (2*p-2)) :
    Plateau (2*p) := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hN : ¬IsSquare (-1:ZMod p) := fun h => ZMod.exists_sq_eq_neg_one_iff.mp h (by omega)
  have h2 : (2:ZMod p) ≠ 0 := by
    have h : ¬ IsSquare (2:ZMod p) :=
      fun h => by have := (ZMod.exists_sq_eq_two_iff (by omega)).mp h; omega
    exact fun e => h ⟨0,by simp [e]⟩
  have hu : ((2:ℤ):ZMod p) ≠ 0 := by norm_cast
  have he : (↑(2*p-1:ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  apply complete_plateau (by omega) (isPrimePow_nat_iff _ |>.mpr ⟨_,1,hq,by decide,pow_one _⟩)
  intro a ha hal hd D
  rcases paired_divisors hp hq ha hal hd with e | e | e | e <;> subst a
  · apply hs
    apply odd_quotient (by omega) _ D
    rw [Nat.add_sub_cancel,show 2*p*(2*p-1)/2 = p*(2*p-1) from
      Nat.div_eq_of_eq_mul_left (by decide) (by ring)]
    exact (Nat.odd_iff.mpr (by omega : p % 2 = 1)).mul (Nat.odd_iff.mpr (by omega))
  · rw [show 2*p*(2*p-1)/p = 2*(2*p-1) from
      Nat.div_eq_of_eq_mul_left (by omega) (by ring)] at D
    let b := 2*(2*p-1)+1
    have hd' : 2*p*(2*p-1)+p+b = 2*((p+1)/2*b) := by
      rw [← mul_assoc,show 2*((p+1)/2)=p+1 by omega]
      unfold b
      ring
    have ht := (D.residue p 2 _ hd' (by push_cast; ring) hu).1
    have hev : Even ((p+1)/2*b) := Even.mul_right (Nat.even_iff.mpr (by omega)) _
    rw [hev.neg_one_pow,one_mul] at ht
    have ht' : IsSquare (2:ZMod p) := by
      rw [show (1:ZMod p) - ↑(2*(2*p-1)+1:ℕ) = 2 by
        rw [Nat.cast_add,Nat.cast_mul,he]; norm_num] at ht
      exact ht
    have := (ZMod.exists_sq_eq_two_iff (by omega)).mp ht'
    omega
  · rw [Nat.mul_div_cancel _ (by omega : 0 < 2*p-1)] at D
    have hd' : 2*p*(2*p-1)+(2*p-1)+(2*p+1) = 2*(p*(2*p+1)) := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ 2*p)
      nlinarith [congrArg (2*p * ·) this]
    have ht := (D.residue p 2 _ hd' (by push_cast; ring) hu).2 (by rw [he];simp)
    have hv : Odd (p*(2*p+1)) := (Nat.odd_iff.mpr (by omega : p % 2 = 1)).mul
      (Nat.odd_iff.mpr (by omega))
    apply hN
    simpa only [hv.neg_one_pow,he,neg_neg,one_pow,mul_one] using ht
  · rw [Nat.mul_div_cancel_left _ (by omega : 0 < 2*p),Nat.sub_add_cancel (by omega)] at D
    have hd' : 2*p*(2*p-1)+2*p+2*p = 2*(p*(2*p+1)) := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ 2*p)
      nlinarith [congrArg (2*p * ·) this]
    have ht := (D.residue p 2 _ hd' (by push_cast; ring) hu).1
    have hv : Odd (p*(2*p+1)) := (Nat.odd_iff.mpr (by omega : p % 2 = 1)).mul
      (Nat.odd_iff.mpr (by omega))
    exact hN (by simpa [hv.neg_one_pow] using ht)

end SharpMoore.General

