module

public import EvenMatrix
public import Paired

/-!
# A binary criterion at twice any odd squarefree number

For odd class sizes x dividing m the direct and projected tests give a
binary system on the indicator of x. For even class sizes 2x the rational
quotient square forces the indicator of m/x into the homogeneous system.
-/

@[expose] public section
namespace MooreArithmetic
open Matrix SharpMoore.General
variable {m x y p : ℕ}

/-- No nonunit solution has the indicated residue class for an odd
candidate. No nonunit homogeneous solution passes the remaining square test. -/
def EvenCriterion (m : ℕ) : Prop :=
  ∀ z : m.primeFactors → ZMod 2, z ≠ 0 →
    let u := supportProduct m.primeFactors z
    (evenLap m.primeFactors *ᵥ z = evenTarget m.primeFactors false →
      u % 4 ≠ 1 ∧ ¬IsSquare (2*m - 2*(m/u))) ∧
    (evenLap m.primeFactors *ᵥ z = evenTarget m.primeFactors true → u % 4 ≠ 3)

private theorem two_squarefree (hs : Squarefree m) (hm : Odd m) :
    Squarefree (2*m) :=
  (Nat.squarefree_mul (Nat.coprime_two_left.mpr hm)).mpr ⟨Nat.prime_two.squarefree, hs⟩

private theorem even_complement (hs : Squarefree m) (hm : Odd m) (hy : y ∣ m)
    (hq : IsSquare (2*m - 2*(m/y))) :
    evenLap m.primeFactors *ᵥ cutVector m.primeFactors y.primeFactors =
      evenTarget m.primeFactors false := by
  have hy0 : 0 < y := Nat.pos_of_dvd_of_pos hy (Nat.pos_of_ne_zero hs.ne_zero)
  have he : 2*m - 2*(m/y) = (2*(m/y)) * (y-1) := by
    rw [Nat.mul_sub, mul_assoc, Nat.div_mul_cancel hy, mul_one]
  apply even_matrix hs hm hy false
  intro p hp hd
  constructor
  · intro _
    have hle : 2*(m/y) ≤ 2*m := Nat.mul_le_mul_left 2 (Nat.div_le_self _ _)
    have hz : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have hq' := hq.map (Nat.castRingHom (ZMod p))
    change IsSquare (↑(2*m - 2*(m/y) : ℕ) : ZMod p) at hq'
    simp only [Nat.cast_sub hle, Nat.cast_mul, hz, mul_zero,
      zero_sub, Nat.cast_ofNat] at hq'
    simpa [neg_mul] using hq'
  · intro hny
    have hpx : p ∣ m/y := by
      have h := hp.dvd_mul.mp (show p ∣ y*(m/y) by rw [Nat.mul_div_cancel' hy]; exact hd)
      exact h.resolve_left hny
    have hsf := Squarefree.squarefree_of_dvd
      (mul_dvd_mul_left 2 (Nat.div_dvd_of_dvd hy)) (two_squarefree hs hm)
    rw [he] at hq
    obtain ⟨z,hz⟩ := hq
    have hzz : p ∣ z*z := by
      rw [← hz]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpx _) _
    have hpz := (hp.dvd_mul.mp hzz).elim id id
    have hpy : p ∣ y-1 := hsf.dvd_of_squarefree_of_mul_dvd_mul_right
      (by rw [hz]; exact mul_dvd_mul hpz hpz)
    have hz' := (ZMod.natCast_eq_zero_iff _ _).mpr hpy
    rw [Nat.cast_sub hy0, Nat.cast_one, sub_eq_zero] at hz'
    simp [hz']

private theorem residue_unit (hs : Squarefree m) (hm : Odd m)
    (hp : p.Prime) (hd : p ∣ m) : ((↑(2*m/p : ℕ) : ℤ) : ZMod p) ≠ 0 := by
  have hdp := dvd_mul_of_dvd_right hd 2
  rw [Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_div_iff_mul_dvd hdp]
  exact Nat.squarefree_iff_prime_squarefree.mp (two_squarefree hs hm) p hp

private theorem odd_label (hs : Squarefree m) (hm : Odd m) (hx : x ∣ m)
    (D : Tests (2*m) x (2*m*(2*m-1)/x+1)) :
    evenLap m.primeFactors *ᵥ cutVector m.primeFactors x.primeFactors =
      evenTarget m.primeFactors (decide (x%4=3)) := by
  have hmo := Nat.odd_iff.mp hm
  have hxo := Nat.odd_iff.mp (hm.of_dvd_nat hx)
  let b := 2*(m/x)*(2*m-1)+1
  have he : 2*m*(2*m-1)/x+1 = b := by
    unfold b
    congr 1
    apply Nat.div_eq_of_eq_mul_left (by omega)
    rw [mul_right_comm (2*(m/x)) (2*m-1) x, mul_assoc 2 (m/x) x, Nat.div_mul_cancel hx]
  rw [he] at D
  have hb : Odd b := by
    unfold b
    rw [mul_assoc]
    exact ⟨_, rfl⟩
  have hd : 2*m*(2*m-1)+x+b = 2*((x+1)/2*b) := by
    have hbx : b*x = 2*m*(2*m-1)+x := by
      rw [← he, add_mul, one_mul, Nat.div_mul_cancel (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hx _) _)]
    rw [← hbx, ← mul_assoc, show 2*((x+1)/2) = x+1 by omega, add_mul x 1 b, one_mul, mul_comm b]
  apply even_matrix hs hm hx
  intro p hp hpm
  let _ : Fact p.Prime := ⟨hp⟩
  have hu := residue_unit hs hm hp hpm
  have hmul : (p:ℤ) * (↑(2*m/p : ℕ) : ℤ) = ↑(2*m : ℕ) := by
    exact_mod_cast Nat.mul_div_cancel' (dvd_mul_of_dvd_right hpm 2)
  have ht := D.residue p _ _ hd hmul hu
  have hpz : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpm
  have hbe : 1 - (b : ZMod p) = 2 * (↑(m/x) : ZMod p) := by
    unfold b
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_mul,
      hpz,Nat.cast_one,Nat.cast_ofNat]
    ring
  let s : ZMod p := if decide (x%4=3) then -1 else 1
  have hsg : (-1:ZMod p)^((x+1)/2*b) = -s := by
    rw [pow_mul]
    by_cases hc : x%4=3
    · have he' : Even ((x+1)/2) := Nat.even_iff.mpr (by omega)
      simp [he'.neg_one_pow,s,hc]
    · have ho : Odd ((x+1)/2) := Nat.odd_iff.mpr (by omega)
      simp [ho.neg_one_pow,hb.neg_one_pow,s,hc]
  rw [hsg,hbe] at ht
  constructor
  · intro _
    change IsSquare (s * _)
    simpa [neg_mul] using ht.1
  · intro hn
    have hx0 : (x:ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.natCast_eq_zero_iff]
    have ht' := ht.2 hx0
    obtain ⟨j,hj⟩ := hb
    rw [hj,pow_succ',← mul_assoc] at ht'
    have hv := IsSquare.of_mul_right (pow_ne_zero _ (neg_ne_zero.mpr hx0)) ht'
      ((even_two_mul j).isSquare_pow _)
    simpa [s] using hv

private theorem edge_exclusion (hs : Squarefree m) (hm : Odd m) (hsize : 9 ≤ m)
    (hp : p.Prime) (hd : p ∣ m) (hneg : ¬ IsSquare (-1 : ZMod p))
    (x : ℕ) (he : x = 2*m ∨ x = 2*m-1)
    (D : Tests (2*m) x (2*m*(2*m-1)/x+1)) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hu := residue_unit hs hm hp hd
  have hmul : (p:ℤ) * (↑(2*m/p : ℕ) : ℤ) = ↑(2*m : ℕ) := by
    exact_mod_cast Nat.mul_div_cancel' (dvd_mul_of_dvd_right hd 2)
  have hol : Odd (m*(2*m+1)) := hm.mul ⟨m, rfl⟩
  have hz : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hq : 2*m*(2*m-1) + 2*m = 2*m*(2*m) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  rcases he with rfl | rfl
  · rw [Nat.mul_div_cancel_left _ (by omega), Nat.sub_add_cancel (by omega)] at D
    have hh : 2*m*(2*m-1)+2*m+2*m = 2*(m*(2*m+1)) := by rw [hq]; ring
    have ht := (D.residue p _ _ hh hmul hu).1
    apply hneg
    simpa [hol.neg_one_pow, hz] using ht
  · rw [Nat.mul_div_cancel _ (by omega)] at D
    have hh : 2*m*(2*m-1)+(2*m-1)+(2*m+1) = 2*(m*(2*m+1)) := by
      rw [← mul_assoc 2 m, mul_add (2*m) (2*m) 1, mul_one]
      omega
    have hqz : (↑(2*m-1 : ℕ) : ZMod p) = -1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul,hz]
      simp
    have ht := (D.residue p _ _ hh hmul hu).2 (by rw [hqz]; simp)
    apply hneg
    simpa [hol.neg_one_pow,hqz] using ht

private theorem vector_ne {u : ℕ} (hs : Squarefree m) (hu : u ∣ m) (hl : 1 < u) :
    cutVector m.primeFactors u.primeFactors ≠ 0 := by
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hl
  intro hz
  have h := congrFun hz (⟨p, Nat.primeFactors_mono hu hs.ne_zero hp⟩ : m.primeFactors)
  simp [cutVector, hp] at h

/-- A binary criterion valid for any number of prime factors of m. -/
theorem even_eliminated (hsize : 9 ≤ m) (hm : Odd m) (hs : Squarefree m)
    (hq : (2*m-1).Prime) (hp : p.Prime) (hdp : p ∣ m) (hp4 : p%4 = 3)
    (hc : EvenCriterion m) : Eliminated (2*m) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hneg : ¬ IsSquare (-1 : ZMod p) := fun h => ZMod.exists_sq_eq_neg_one_iff.mp h hp4
  intro a ha hu hd D
  by_cases hae : a = 2*m ∨ a = 2*m-1
  · exact edge_exclusion hs hm hsize hp hdp hneg a hae D
  have halt : a < 2*m := by omega
  have ham : a ∣ 2*m := by
    obtain ⟨x,y,hx,hy,he⟩ := Nat.dvd_mul.mp hd
    rcases (Nat.dvd_prime hq).mp hy with rfl | rfl
    · simpa [← he] using (show x*1 ∣ 2*m by simpa using hx)
    · have hda : 2*m-1 ∣ a := by rw [← he]; exact dvd_mul_left _ _
      exact (hae (Or.inr (Nat.eq_of_dvd_of_lt_two_mul (by omega) hda (by omega)))).elim
  obtain ⟨d,x,hd,hx,he⟩ := Nat.dvd_mul.mp ham
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with rfl | rfl
  · rw [one_mul] at he
    subst x
    have hodd := Nat.odd_iff.mp (hm.of_dvd_nat hx)
    have h := hc _ (vector_ne hs hx ha)
    dsimp only at h
    rw [supportProduct_cutVector hs hx] at h
    have he := odd_label hs hm hx D
    by_cases h3 : a%4=3
    · exact h.2 (by simpa [h3] using he) h3
    · exact (h.1 (by simpa [h3] using he)).1 (by omega)
  · subst a
    have hxd : 0 < x := by omega
    let y := m/x
    have hxy : x*y = m := Nat.mul_div_cancel' hx
    have hy : y ∣ m := ⟨x, by rw [mul_comm, hxy]⟩
    have hyl : 1 < y := by
      by_contra! hy'
      have hle := Nat.mul_le_mul_left x hy'
      rw [hxy, mul_one] at hle
      omega
    have hb : Odd (2*m*(2*m-1)/(2*x)+1-1) := by
      rw [Nat.add_sub_cancel, Nat.div_eq_of_eq_mul_right (by omega : 0 < 2*x)
        (show 2*m*(2*m-1) = 2*x*(y*(2*m-1)) by rw [← mul_assoc, mul_assoc 2 x y,hxy])]
      exact (hm.of_dvd_nat hy).mul (Nat.odd_iff.mpr (by omega))
    have hq' := odd_quotient halt hb D
    have hv : m/y = x := Nat.div_eq_of_eq_mul_left (by omega) hxy.symm
    rw [← hv] at hq'
    have h := hc _ (vector_ne hs hy hyl)
    dsimp only at h
    rw [supportProduct_cutVector hs hy] at h
    exact (h.1 (even_complement hs hm hy hq')).2 hq'

/-- Exact closed-interval maximum from the binary criterion. -/
theorem even_plateau (hsize : 9 ≤ m) (hm : Odd m) (hs : Squarefree m)
    (hq : (2*m-1).Prime) (hp : p.Prime) (hdp : p ∣ m) (hp4 : p%4 = 3)
    (hc : EvenCriterion m) : Plateau (2*m) :=
  complete_plateau (by omega) hq.isPrimePow (even_eliminated hsize hm hs hq hp hdp hp4 hc)

end MooreArithmetic
