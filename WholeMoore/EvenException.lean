module

public import Paired
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Log

/-!
# Sparse even class sizes for twice an odd integer

The quotient condition at class size 2x, for x a proper divisor of m,
forces m = d r² (1 + 2 d t²). Here d is the squarefree part of x.
For m at most X the positive parameters satisfy d r t ≤ √X. Dyadic
rectangles give a uniform upper bound of order √X (log X)² on the
number of exceptional m.
-/

@[expose] public section
namespace MooreDensity

open SharpMoore.General Finset

/-- The quotient obstruction forces the stated parametrization even
without any primality condition on 2m−1 or squarefreeness of m. -/
theorem even_exception {m x : ℕ} (hm : Odd m)
    (hd : x ∣ m) (hlt : x < m)
    (D : Tests (2*m) (2*x) (2*m*(2*m-1)/(2*x)+1)) :
    ∃ d r t : ℕ, 0 < d ∧ 0 < r ∧ 0 < t ∧ m = d*r^2*(1+2*d*t^2) := by
  have hx : 0 < x := Nat.pos_of_dvd_of_pos hd (by omega)
  have ho : Odd (2*m*(2*m-1)/(2*x)+1-1) := by
    rw [Nat.add_sub_cancel, Nat.div_eq_of_eq_mul_right (by omega : 0 < 2*x)
      (show 2*m*(2*m-1) = 2*x*(m/x*(2*m-1)) by
        rw [← mul_assoc, mul_assoc 2 x (m/x), Nat.mul_div_cancel' hd])]
    exact (hm.of_dvd_nat (Nat.div_dvd_of_dvd hd)).mul (Nat.odd_iff.mpr (by omega))
  obtain ⟨z,hz⟩ := odd_quotient (by omega) ho D
  obtain ⟨r,d,he,hf⟩ := exists_sq_mul_squarefree x
  have hd' : d ∣ m := dvd_trans ⟨r^2,(mul_comm _ _).trans he |>.symm⟩ hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd' (by omega)
  have hrpos : 0 < r := by
    by_contra! h
    rw [show r=0 by omega, zero_pow (by decide : 2 ≠ 0), zero_mul] at he
    omega
  have hs : Squarefree (2*d) :=
    (Nat.squarefree_mul (Nat.coprime_two_left.mpr (hm.of_dvd_nat hd'))).mpr
      ⟨Nat.prime_two.squarefree, hf⟩
  have hdz : 2*x ∣ z^2 := by
    rw [sq, ← hz]
    exact Nat.dvd_sub (mul_dvd_mul_left 2 hd) (dvd_refl _)
  obtain ⟨u,hu⟩ := hdz
  rw [← he, show 2*(r^2*d)*u = r^2*(2*d*u) by ring] at hu
  obtain ⟨w, hw⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show r^2 ∣ z^2 from ⟨2*d*u,hu⟩)
  rw [hw, mul_pow] at hu
  have hw' := Nat.mul_left_cancel (by positivity : 0 < r^2) hu
  obtain ⟨t,ht⟩ := (hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (show 2*d ∣ w^2 from ⟨u,hw'⟩)
  have htpos : 0 < t := by
    by_contra! h
    rw [hw,ht,show t=0 by omega,mul_zero,mul_zero,mul_zero] at hz
    omega
  refine ⟨d,r,t,hdpos,hrpos,htpos,?_⟩
  have h : 2*m = 2*x + z*z := by omega
  apply Nat.mul_left_cancel (show 0 < 2 by decide)
  rw [h, hw, ht, ← he]
  ring

/-- Positive triples with product at most Y. -/
def factorTriples (Y : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 Y ×ˢ Icc 1 Y ×ˢ Icc 1 Y).filter fun z => z.1*z.2.1*z.2.2 ≤ Y

private theorem mem_triples {d r t Y : ℕ} :
    (d,r,t) ∈ factorTriples Y ↔ 0 < d ∧ 0 < r ∧ 0 < t ∧ d*r*t ≤ Y := by
  simp only [factorTriples, mem_filter, mem_product, mem_Icc]
  constructor
  · exact fun ⟨⟨⟨hd,_⟩,⟨hr,_⟩,ht,_⟩,h⟩ => ⟨hd,hr,ht,h⟩
  · rintro ⟨hd,hr,ht,h⟩
    have hdr := (Nat.le_mul_of_pos_right _ ht).trans h
    exact ⟨⟨⟨hd,(Nat.le_mul_of_pos_right _ hr).trans hdr⟩,
      ⟨hr,(Nat.le_mul_of_pos_left _ hd).trans hdr⟩,
      ht,(Nat.le_mul_of_pos_left _ (Nat.mul_pos hd hr)).trans h⟩,h⟩

/-- Every m in this set is a candidate parameter. Membership does not
by itself imply the existence of an incidence structure. -/
def evenExceptions (X : ℕ) : Finset ℕ :=
  ((factorTriples X.sqrt).image fun z => z.1*z.2.1^2*(1+2*z.1*z.2.2^2)).filter (· ≤ X)

theorem mem_evenExceptions {m X : ℕ} :
    m ∈ evenExceptions X ↔ m ≤ X ∧
    ∃ d r t : ℕ, 0 < d ∧ 0 < r ∧ 0 < t ∧ m = d*r^2*(1+2*d*t^2) := by
  rw [evenExceptions, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨⟨d,r,t⟩,hp,he⟩,hm⟩
    obtain ⟨hd,hr,ht,-⟩ := mem_triples.mp hp
    exact ⟨hm,d,r,t,hd,hr,ht,he.symm⟩
  · rintro ⟨hm,d,r,t,hd,hr,ht,rfl⟩
    refine ⟨⟨(d,r,t),mem_triples.mpr ⟨hd,hr,ht,Nat.le_sqrt.mpr ?_⟩,rfl⟩,hm⟩
    rw [show d*r^2*(1+2*d*t^2) = d*r^2 + 2*(d*r*t*(d*r*t)) by ring] at hm
    omega

/-- Cover the triples by dyadic rectangles in the first two coordinates.
The two side lengths multiply to 2ⁱ 2ʲ, so at most Y lattice points
occur in each rectangle extended to the appropriate third coordinate. -/
theorem card_factorTriples (Y : ℕ) :
    (factorTriples Y).card ≤ Y * (Nat.log 2 Y + 1)^2 := by
  let R (i j : ℕ) := Ico (2^i) (2^(i+1)) ×ˢ Ico (2^j) (2^(j+1)) ×ˢ Icc 1 (Y / (2^i*2^j))
  have hb (i j : ℕ) : (R i j).card ≤ Y := by
    unfold R
    rw [card_product,card_product,Nat.card_Ico,Nat.card_Ico,Nat.card_Icc,
      Nat.add_sub_cancel,pow_succ,pow_succ,show 2^i*2-2^i = 2^i by omega,
      show 2^j*2-2^j = 2^j by omega,← mul_assoc]
    exact Nat.mul_div_le Y (2^i*2^j)
  let D := range (Nat.log 2 Y + 1)
  have hs : factorTriples Y ⊆ (D ×ˢ D).biUnion (fun z => R z.1 z.2) := by
    rintro ⟨d,r,t⟩ hz
    obtain ⟨hd,hr,ht,h⟩ := mem_triples.mp hz
    have hdr := (Nat.le_mul_of_pos_right _ ht).trans h
    have hd' := (Nat.le_mul_of_pos_right _ hr).trans hdr
    have hr' := (Nat.le_mul_of_pos_left _ hd).trans hdr
    have hpd := Nat.pow_log_le_self 2 hd.ne'
    have hpr := Nat.pow_log_le_self 2 hr.ne'
    refine mem_biUnion.mpr ⟨(Nat.log 2 d,Nat.log 2 r),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) hd')),
       mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b:=2) hr'))⟩,
      mem_product.mpr ⟨mem_Ico.mpr ⟨hpd, Nat.lt_pow_succ_log_self (by decide : 1<2) d⟩,
        mem_product.mpr ⟨mem_Ico.mpr ⟨hpr, Nat.lt_pow_succ_log_self (by decide : 1<2) r⟩,
          mem_Icc.mpr ⟨ht,?_⟩⟩⟩⟩
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right t (Nat.mul_le_mul hpd hpr)).trans h
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  have h := sum_le_card_nsmul (D ×ˢ D) (fun z => (R z.1 z.2).card) Y (fun z _ => hb z.1 z.2)
  simpa only [card_product, D, card_range, nsmul_eq_mul, Nat.cast_id, sq, mul_comm Y] using h

/-- Explicit uniform counting bound for the even-class exceptions. -/
theorem card_evenExceptions (X : ℕ) :
    (evenExceptions X).card ≤ X.sqrt * (Nat.log 2 X.sqrt + 1)^2 :=
  (card_filter_le _ _).trans (card_image_le.trans (card_factorTriples X.sqrt))

end MooreDensity
