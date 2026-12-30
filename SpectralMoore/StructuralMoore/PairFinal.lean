module

public import Paired
public import PairEven
public import PairMixed

/-!
# The two odd prime factor criterion
-/

@[expose] public section
namespace SharpMoore.General

theorem all_classes {p r a : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hq : Nat.Prime (2*p*r-1)) (ha : 1 < a) (hu : a ≤ 2*p*r)
    (hd : a ∣ (2*p*r)*(2*p*r-1)) :
    (a=2 ∨ a=2*p ∨ a=2*r) ∨ (a=p ∨ a=r) ∨ (a=p*r ∨ a=2*p*r-1 ∨ a=2*p*r) := by
  have hn := hq.two_le
  obtain ⟨t,u,ht,hu',rfl⟩ := Nat.dvd_mul.mp hd
  rcases (Nat.dvd_prime hq).mp hu' with rfl|rfl
  · obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp ht
    obtain ⟨l,m,hl,hm,rfl⟩ := Nat.dvd_mul.mp hx
    rcases (Nat.dvd_prime Nat.prime_two).mp hl with rfl|rfl <;>
      rcases (Nat.dvd_prime hp).mp hm with rfl|rfl <;>
      rcases (Nat.dvd_prime hr).mp hy with rfl|rfl <;> simp_all
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Nat.eq_of_dvd_of_lt_two_mul (by omega)
      (dvd_mul_left _ _) (by omega)))))

theorem remaining_exclusions {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp3 : p%8 = 3) (hr5 : r%8 = 5) {a : ℕ}
    (ha : a=p*r ∨ a=2*p*r-1 ∨ a=2*p*r)
    (D : Tests (2*p*r) a ((2*p*r)*(2*p*r-1)/a+1)) : False := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hm : p*r%4=3 := by rw [Nat.mul_mod,show p%4=3 by omega,show r%4=1 by omega]
  have hq : 2 ≤ 2*p*r-1 := by rw [mul_assoc];omega
  have hN : ¬IsSquare (-1:ZMod p) := fun h => ZMod.exists_sq_eq_neg_one_iff.mp h (by omega)
  have h2 : (2:ZMod p) ≠ 0 := by
    have h : ¬ IsSquare (2:ZMod p) :=
      fun h => by have := (ZMod.exists_sq_eq_two_iff (by omega)).mp h; omega
    exact fun e => h ⟨0,by simp [e]⟩
  have hur : ((r:ℕ):ZMod p) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff r p).mp he
    rcases (Nat.dvd_prime hr).mp hd with h|h <;> omega
  have hu : ((2*r:ℤ):ZMod p) ≠ 0 := by
    push_cast
    exact mul_ne_zero h2 hur
  have he : (↑(2*p*r-1:ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega)]
    simp
  have hodd : Odd (p*r*(2*p*r+1)) :=
    (Nat.odd_iff.mpr (by omega : (p*r)%2=1)).mul (Nat.odd_iff.mpr (by rw [mul_assoc];omega))
  rcases ha with e|e|e <;> subst a
  · rw [show 2*p*r*(2*p*r-1)/(p*r) = 2*(2*p*r-1) from
      Nat.div_eq_of_eq_mul_left (by omega) (by ring)] at D
    let b := 2*(2*p*r-1)+1
    have hd' : 2*p*r*(2*p*r-1)+p*r+b = 2*((p*r+1)/2*b) := by
      rw [← mul_assoc 2 ((p*r+1)/2),show 2*((p*r+1)/2)=p*r+1 by omega]
      unfold b
      ring
    have ht := (D.residue p (2*r) _ hd' (by push_cast; ring) hu).1
    have hev : Even ((p*r+1)/2*b) := Even.mul_right (Nat.even_iff.mpr (by omega)) _
    rw [hev.neg_one_pow,one_mul] at ht
    rw [show (1:ZMod p) - ↑(2*(2*p*r-1)+1:ℕ) = 2 by
        rw [Nat.cast_add,Nat.cast_mul,he]; norm_num] at ht
    have := (ZMod.exists_sq_eq_two_iff (by omega)).mp ht
    omega
  · rw [Nat.mul_div_cancel _ (by omega : 0 < 2*p*r-1)] at D
    have hd' : 2*p*r*(2*p*r-1)+(2*p*r-1)+(2*p*r+1) = 2*(p*r*(2*p*r+1)) := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ 2*p*r)
      nlinarith [congrArg (2*p*r * ·) this]
    have ht := (D.residue p (2*r) _ hd' (by push_cast; ring) hu).2 (by rw [he];simp)
    apply hN
    simpa only [hodd.neg_one_pow,he,neg_neg,one_pow,mul_one] using ht
  · rw [Nat.mul_div_cancel_left _ (by omega : 0 < 2*p*r),Nat.sub_add_cancel (by omega)] at D
    have hd' : 2*p*r*(2*p*r-1)+2*p*r+2*p*r = 2*(p*r*(2*p*r+1)) := by
      have := Nat.sub_add_cancel (by omega : 1 ≤ 2*p*r)
      nlinarith [congrArg (2*p*r * ·) this]
    have ht := (D.residue p (2*r) _ hd' (by push_cast; ring) hu).1
    exact hN (by simpa [hodd.neg_one_pow] using ht)

/-- A symbolic degree family including k=30. -/
theorem two_prime_factors {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp3 : p%8 = 3) (hr5 : r%8 = 5) (hpr : p < r) (hq : Nat.Prime (2*p*r-1)) :
    Plateau (2*p*r) := by
  have hk : 17 ≤ 2*p*r := by nlinarith [show 3 ≤ p by omega,show 5 ≤ r by omega]
  apply complete_plateau hk ((isPrimePow_nat_iff _).mpr ⟨_,1,hq,by decide,pow_one _⟩)
  intro a ha hu hd D
  rcases all_classes hp hr hq ha hu hd with h|h|h
  · exact even_exclusions hp hr hp3 hr5 hpr h D
  · exact mixed_exclusions hp hr hp3 hr5 hpr h D
  · exact remaining_exclusions hp hr hp3 hr5 h D

theorem thirty_symbolic : Plateau 30 :=
  two_prime_factors (p := 3) (r := 5) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

end SharpMoore.General

