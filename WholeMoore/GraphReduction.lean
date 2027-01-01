module

public import EvenException
public import OddException
public import Maxima

/-!
# A graph reduction with no squarefreeness assumption
-/

@[expose] public section
namespace MooreDensity
noncomputable section

open SharpMoore.General
variable {m p X : ℕ}

def edgeFree (m : ℕ) := ∃ p : ℕ, p.Prime ∧ p%4 = 3 ∧ p ∣ m ∧ ¬p ∣ m/p

def oddBad (m : ℕ) := ∃ x z : ℕ, m=x*z ∧ 1<x ∧ Odd x ∧ Odd z ∧ OddLocal x z

private theorem edge_exclusion (hu' : ¬ p ∣ m / p) (hm : Odd m) (hsize : 9 ≤ m)
    (hp : p.Prime) (hd : p ∣ m) (hneg : ¬ IsSquare (-1 : ZMod p))
    (x : ℕ) (he : x = 2*m ∨ x = 2*m-1)
    (D : Tests (2*m) x (2*m*(2*m-1)/x+1)) : False := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : ¬ p ∣ 2 := by
    intro h
    have h2 := ((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one
    have := Nat.odd_iff.mp hm
    subst p
    omega
  have hu : ((↑(2*m/p : ℕ) : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff,Nat.mul_div_assoc _ hd]
    exact fun h => (hp.dvd_mul.mp h).elim hp2 hu'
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

theorem eliminate (hsize : 9 ≤ m) (hm : Odd m) (hq : (2*m-1).Prime)
    (hed : edgeFree m) (hu : m ≤ X) (hev : m ∉ evenExceptions X) (ho : ¬oddBad m) :
    Eliminated (2*m) := by
  obtain ⟨p,hp,hp4,hdp,hv⟩ := hed
  let _ : Fact p.Prime := ⟨hp⟩
  have hneg : ¬ IsSquare (-1 : ZMod p) := fun h => ZMod.exists_sq_eq_neg_one_iff.mp h hp4
  intro a ha hu' hd D
  by_cases hae : a = 2*m ∨ a = 2*m-1
  · exact edge_exclusion hv hm hsize hp hdp hneg a hae D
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
    obtain ⟨z,hz⟩ := hx
    have hx' := hm.of_dvd_nat (show a ∣ m from ⟨z,hz⟩)
    have hz' := hm.of_dvd_nat (show z ∣ m from ⟨a,by rw [mul_comm,hz]⟩)
    exact ho ⟨a,z,hz,ha,hx',hz',odd_local (by rw [hz,mul_assoc]) ha hx' hz' D⟩
  · subst a
    exact hev (mem_evenExceptions.mpr ⟨hu,even_exception hm hx (by omega) D⟩)

theorem outside_exceptions (hsize : 9 ≤ m) (hm : Odd m) (hq : (2*m-1).Prime)
    (hed : edgeFree m) (hu : m ≤ X) (hev : m ∉ evenExceptions X) (ho : ¬oddBad m) :
    Plateau (2*m) :=
  complete_plateau (by omega) hq.isPrimePow (eliminate hsize hm hq hed hu hev ho)

end
end MooreDensity

