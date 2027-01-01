module

public import Grid

/-!
# Fixed pairs in the determinant-one array

These implications take integer-square conditions as hypotheses. They
separate the arithmetic consequences from the argument that discards
exceptional progressions using local tests.
-/

@[expose] public section
namespace MooreDensity.DetBox

/-- The primitive-triple alternative, retaining both the scale and the
congruence on the odd leg. -/
def Pythagorean (k a : ℕ) : Prop :=
  ∃ s t n x : ℕ, 0 < s ∧ 1 < t ∧ t < n ∧ 0 < x ∧
    Nat.Coprime s t ∧ 4 ∣ s ∧ Odd t ∧ Odd n ∧ s^2+t^2 = n^2 ∧
    x%4 = 3 ∧ k = x*n^2 ∧ a = x*t^2 ∧ s^2*x ≡ 1 [MOD t^2]

variable {k a b u y v x : ℕ}

private theorem square_factor {m n : ℕ} (hc : m.Coprime n)
    (hs : IsSquare (m*n)) : IsSquare m := by
  obtain ⟨r,hr⟩ := hs
  refine ⟨r.gcd m,?_⟩
  rw [← sq, ← Nat.pow_gcd_pow, sq, sq, ← hr, Nat.gcd_mul_left, hc.symm.gcd_eq_one, mul_one]

private theorem positive_factor {e : ℤ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (he : e = 1 ∨ e = -1) (hs : IsSquare (e * m * n)) : e = 1 ∧ IsSquare (m*n) := by
  rcases he with rfl|rfl
  · rw [one_mul, ← Nat.cast_mul] at hs
    exact ⟨rfl, Int.isSquare_natCast_iff.mp hs⟩
  · have hh := hs.nonneg
    rw [neg_mul,one_mul,neg_mul] at hh
    exact False.elim ((not_le_of_gt (by positivity : (0:ℤ) < m*n)) (neg_nonneg.mp hh))

private theorem negative_factor {e : ℤ} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (he : e = 1 ∨ e = -1) (hs : IsSquare (-e * m * n)) :
    e = -1 ∧ IsSquare (m*n) := by
  obtain ⟨h₁,h₂⟩ := positive_factor hm hn (e := -e) (by omega) hs
  exact ⟨by omega,h₂⟩

private theorem odd_sign {n : ℕ} (ho : Odd n) :
    ((-1:ℤ)^((n+1)/2) = 1 → n%4 = 3) ∧
    ((-1:ℤ)^((n+1)/2) = -1 → n%4 = 1) := by
  have hn := Nat.odd_iff.mp ho
  rcases Nat.even_or_odd ((n+1)/2) with h|h
  · rw [h.neg_one_pow]
    have := Nat.even_iff.mp h
    omega
  · rw [h.neg_one_pow]
    have := Nat.odd_iff.mp h
    omega

private theorem mod_A (h : Grid k a b u y v x) :
    signA k a b = (-1:ℤ)^((a+1)/2) := by
  have he : k*(k-1)+a+b = 2 * (((a+1)/2)*b) := by
    have ha := Nat.odd_iff.mp h.oddA
    rw [h.area, ← mul_assoc, show 2*((a+1)/2)=a+1 by omega, add_mul, one_mul]
  rw [signA, he, Nat.mul_div_cancel_left _ (by decide), pow_mul]
  rcases signed ((a+1)/2) with hs|hs
  · rw [hs, one_pow]
  · rw [hs, h.oddB.neg_one_pow]

private theorem prod_coprime (h : Grid k a b u y v x) :
    (u*x).Coprime (v*y) := by
  rw [h.det]
  exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)

private theorem sign_residues (h : Grid k a b u y v x) :
    (signA k a b = 1 → a%4 = 3) ∧ (signB b = 1 → b%4 = 3) ∧
    (signA k a b = -1 → a%4 = 1) ∧ (signB b = -1 → b%4 = 1) := by
  rw [mod_A h]
  exact ⟨(odd_sign h.oddA).1,(odd_sign h.oddB).1,(odd_sign h.oddA).2,
    (odd_sign h.oddB).2⟩

private theorem square_pattern (n : ℕ) :
    ((n^2)%8=0 ∧ 4 ∣ n) ∨ (n^2)%8=4 ∨ (n^2)%8=1 := by
  have cert : ∀ m : Fin 8, ((m.val^2)%8=0 ∧ 4 ∣ m.val) ∨
      (m.val^2)%8=4 ∨ (m.val^2)%8=1 := by decide +kernel
  have h := cert ⟨n%8,Nat.mod_lt n (by decide)⟩
  change (((n%8)^2)%8=0 ∧ 4 ∣ n%8) ∨ ((n%8)^2)%8=4 ∨ ((n%8)^2)%8=1 at h
  rw [← Nat.pow_mod] at h
  omega

private theorem triples {s t n : ℕ} (h : s^2 + t^2 = n^2) (ho : Odd (t^2)) :
    4 ∣ s ∧ t^2%8=1 ∧ n^2%8=1 := by
  have := Nat.odd_iff.mp ho
  have hs := square_pattern s
  have ht := square_pattern t
  have hn := square_pattern n
  omega

theorem Grid.fixed_xy (h : Grid k a b u y v x)
    (hB : IsSquare (-signB b * (x:ℤ) * y))
    (hA : IsSquare (-signA k a b * (x:ℤ) * y)) :
    IsSquare a ∧ (k%4=0 ∨ k%4=1) := by
  obtain ⟨_,hy,_,hx⟩ := h.pos
  obtain ⟨he,hs⟩ := negative_factor hx hy (signed _) hB
  obtain ⟨hf,_⟩ := negative_factor hx hy (signed _) hA
  refine ⟨h.classSize.symm ▸ hs,?_⟩
  have hb := (sign_residues h).2.2.2 he
  have ha := (sign_residues h).2.2.1 hf
  have hab : (a*b)%4=1 := by rw [Nat.mul_mod, ha, hb]
  rw [← h.area] at hab
  have hK : (k*(k-1))%4=0 := by omega
  rw [Nat.mul_mod] at hK
  by_contra hn
  rcases (by omega : k%4 = 2 ∨ k%4 = 3) with h₂|h₃
  · rw [h₂, show (k-1)%4=1 by omega] at hK
    contradiction
  · rw [h₃, show (k-1)%4=2 by omega] at hK
    contradiction

theorem Grid.fixed_xv (h : Grid k a b u y v x)
    (hB : IsSquare (signB b * (x:ℤ) * v))
    (hA : IsSquare (signA k a b * (x:ℤ) * (x+v:ℕ))) : False := by
  obtain ⟨_,_,hv,hx⟩ := h.pos
  obtain ⟨he,hs⟩ := positive_factor hx hv (signed _) hB
  obtain ⟨hf,ht'⟩ := positive_factor hx (Nat.add_pos_left hx v) (signed _) hA
  have hb := (sign_residues h).2.1 he
  have ha := (sign_residues h).1 hf
  have hc := Nat.Coprime.of_dvd (dvd_mul_left x u) (dvd_mul_right v y) (prod_coprime h)
  obtain ⟨t,ht⟩ := square_factor hc hs
  obtain ⟨s,hs⟩ := square_factor hc.symm (by rw [mul_comm]; exact hs)
  obtain ⟨n,hn⟩ := square_factor (Nat.coprime_self_add_right.mpr hc).symm
      (by rw [mul_comm]; exact ht')
  have hto := h.oddA.of_dvd_nat (show t^2 ∣ a by rw [sq,← ht,h.classSize]; exact dvd_mul_right _ _)
  have hd := (triples (s := s) (n := n) (by rw [sq,sq,sq,← hs,← ht,← hn,add_comm]) hto).1
  have hv' : v%4=0 := Nat.dvd_iff_mod_eq_zero.mp (by rw [hs]; exact dvd_mul_of_dvd_left hd _)
  have hu : (u*x)%4=1 := by
    rw [h.det,Nat.add_mod,Nat.mul_mod,hv',zero_mul]; rfl
  have huv : (u*v)%4=0 := by rw [Nat.mul_mod,hv',mul_zero]; rfl
  have heq : b = a + 2*(u*x) + u*v := by
    rw [h.classes,h.classSize]
    nlinarith [h.det]
  omega

theorem Grid.fixed_yu (h : Grid k a b u y v x)
    (hB : IsSquare (signB b * (u:ℤ) * y))
    (hA : IsSquare (signA k a b * (y:ℤ) * (u+y:ℕ))) :
    k%4=3 ∧ Pythagorean k a := by
  obtain ⟨hu,hy,_,hx⟩ := h.pos
  obtain ⟨_,hs'⟩ := positive_factor hu hy (signed _) hB
  obtain ⟨hf,ht'⟩ := positive_factor hy (Nat.add_pos_left hu y) (signed _) hA
  have ha := (sign_residues h).1 hf
  have hc := Nat.Coprime.of_dvd (dvd_mul_right u x) (dvd_mul_left y v) (prod_coprime h)
  obtain ⟨s,hs⟩ := square_factor hc hs'
  obtain ⟨t,ht⟩ := square_factor hc.symm (by rw [mul_comm]; exact hs')
  obtain ⟨n,hn⟩ := square_factor (Nat.coprime_add_self_right.mpr hc.symm).symm
      (by rw [mul_comm]; exact ht')
  rw [← sq] at hs ht hn
  have hto := h.oddA.of_dvd_nat (show t^2 ∣ a by rw [← ht,h.classSize]; exact dvd_mul_left _ _)
  have htri : s^2 + t^2 = n^2 := by rw [← hs,← ht,← hn]
  obtain ⟨hs4,ht8,hn8⟩ := triples htri hto
  have hy4 : y%4=1 := by omega
  have hxy : x%4=3 := by rw [h.classSize,Nat.mul_mod,hy4,mul_one,Nat.mod_mod] at ha; exact ha
  have hk4 : k%4=3 := by
    rw [h.degree,Nat.mul_mod,hxy, show (u+y)%4=1 by omega]
  have hp : 0 < s := by
    by_contra! hn
    rw [show s=0 by omega] at hs
    omega
  have htn : t < n := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have ht1 : 1 < t := by
    by_contra! hle
    have hlt := Nat.pow_le_pow_left hle 2
    have hsn : s+1 ≤ n := by
      by_contra! hle
      have := Nat.pow_le_pow_left (show n ≤ s by omega) 2
      omega
    have := Nat.pow_le_pow_left hsn 2
    nlinarith
  have hst : Nat.Coprime s t := Nat.Coprime.of_dvd
    (show s ∣ u by rw [hs]; exact dvd_pow_self _ (by decide))
    (show t ∣ y by rw [ht]; exact dvd_pow_self _ (by decide)) hc
  refine ⟨hk4,s,t,n,x,hp,ht1,htn,hx,hst,hs4,
    hto.of_dvd_nat (dvd_pow_self t (by decide)),?_,htri,hxy,?_,?_,?_⟩
  · exact (show Odd (n^2) from Nat.odd_iff.mpr (by omega)).of_dvd_nat
      (dvd_pow_self _ (by decide))
  · rw [← hn,h.degree]
  · rw [← ht,h.classSize]
  · rw [← hs,← ht,h.det]
    exact ((Nat.modEq_iff_dvd' (show 1 ≤ v*y+1 by omega)).mpr
      (by rw [Nat.add_sub_cancel]; exact dvd_mul_left _ _)).symm

end MooreDensity.DetBox
