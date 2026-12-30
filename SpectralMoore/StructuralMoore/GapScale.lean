module

public import PrimeCuts
public import Mathlib.NumberTheory.PrimesCongruentOne
/-!
# Sublinear excess on an unconditional unbounded sequence of degrees
-/

@[expose] public section
namespace MooreArithmetic
noncomputable section
open Matrix SharpMoore SharpMoore.General


open MooreGap ProjectiveMoore SimpleGraph

variable {r k p z a : ℕ}

theorem cofactor_prime (hr : 5 ≤ r) (ho : Odd r) (hk : k=2^r+1)
    (hp : p.Prime) (hd : p ∣ k) (hn : p ≠ 3) :
    ∃ d : ℕ, 2 ≤ d ∧ d ∣ r ∧ 2*d ∣ p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    have := (two_power_info hr hk).2
    rintro rfl
    omega
  have hu : (2:ZMod p) ≠ 0 := by
    have ht : ((2:ℕ):ZMod p) ≠ 0 := by
      rw [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_prime Nat.prime_two]
      exact not_or.mpr ⟨hp.ne_one,hp2⟩
    simpa using ht
  have h1 : (2:ZMod p)^r = -1 := by
    have h : (k:ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [hk,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at h
    exact eq_neg_of_add_eq_zero_left h
  have h2 : ((2:ZMod p)^2)^r = 1 := by rw [pow_right_comm,h1]; norm_num
  let d := orderOf ((2:ZMod p)^2)
  have hd' : d ∣ r := orderOf_dvd_of_pow_eq_one h2
  have hd2 : 2 ≤ d := by
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd' (by omega)
    by_contra! hl
    have hh := orderOf_eq_one_iff.mp (show d=1 by omega)
    have ht : ((3:ℕ):ZMod p) = 0 := by
      push_cast
      linear_combination hh
    have h3 := (ZMod.natCast_eq_zero_iff _ _).mp ht
    exact hn (((Nat.dvd_prime Nat.prime_three).mp h3).resolve_left hp.ne_one)
  have hodd : Odd d := Odd.of_dvd_nat ho hd'
  have h2p : 2 ∣ p-1 := by have := hp.odd_of_ne_two hp2; rw [Nat.odd_iff] at this; omega
  exact ⟨d,hd2,hd',(Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd h2p
    (ZMod.orderOf_dvd_card_sub_one (pow_ne_zero _ hu))⟩

theorem order_mod_nine (hm : r%6=1) (hk : k=2^r+1) : k%9=3 := by
  have h : 2^6 ≡ 1 [MOD 9] := by decide
  have e := (h.pow (r/6)).mul_right 2
  rw [← pow_mul,one_pow,one_mul,← pow_succ,show 6*(r/6)+1=r by omega] at e
  have : 2^r%9=2 := e
  omega

theorem other_factor (hm : r%6=1) (hk : k=2^r+1)
    (hz : 1 < z) (hn : z ≠ 3) (hd : z ∣ k) : ∃ p : ℕ, p.Prime ∧ p ∣ z ∧ p ≠ 3 := by
  have h9 := order_mod_nine hm hk
  by_cases h3 : 3 ∣ z
  · obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (show z/3 ≠ 1 by omega)
    refine ⟨p,hp,dvd_trans hp' (Nat.div_dvd_of_dvd h3),?_⟩
    rintro rfl
    have : 9 ∣ k := dvd_trans (show 9 ∣ z by omega) hd
    omega
  · obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (show z ≠ 1 by omega)
    exact ⟨p,hp,hp',fun h => h3 (h ▸ hp')⟩

theorem large_divisor (hr : 5 ≤ r) (hm : r%6=1) (hk : k=2^r+1)
    (hz : 1 < z) (hn : z ≠ 3) (hd : z ∣ k) : 2*r.minFac+1 ≤ z := by
  obtain ⟨p,hp,hpz,hp3⟩ := other_factor hm hk hz hn hd
  obtain ⟨d,hd2,hdr,hdp⟩ := cofactor_prime hr (Nat.odd_iff.mpr (by omega)) hk hp
    (dvd_trans hpz hd) hp3
  have := Nat.minFac_le_of_dvd hd2 hdr
  have := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) hdp
  have := Nat.le_of_dvd (show 0 < z by omega) hpz
  omega

theorem no_third (hr : 5 ≤ r) (hm : r%6=1) (hk : k=2^r+1)
    (he : k=a*3) (hao : Odd a) (hb : (k*(k-1)/a+1)%4=1)
    (E : Strong k a (k*(k-1)/a+1)) : False := by
  have hk4 := (two_power_info hr hk).2
  have h9 := order_mod_nine hm hk
  have ha3 : a%3=1 := by omega
  have hfac : OddFactor 3 k := nat_factor (v:=0) (u:=a)
    (by simp [he,mul_comm]) (by omega)
  have hd : a ∣ k := ⟨3,he⟩
  have hy : k*(k-1)/a+1=3*(k-1)+1 := by
    rw [mul_comm k,Nat.mul_div_assoc _ hd,Nat.div_eq_of_eq_mul_right (by omega) he,mul_comm]
  have ht := (split_signs E hk4 hb hao hy 3 (by decide) hfac (by omega)).2 (by omega)
  rw [ite_eq_right (by omega : ¬a%4=1),← ZMod.natCast_mod,ha3,Nat.cast_one,mul_one] at ht
  exact (by decide : ¬ IsSquare (-1:ZMod 3)) ht

/-- No squarefreeness assumption. If a larger graph exists, both factors of k
must be large compared with the least prime divisor of the exponent. -/
theorem scaled_gap (hr : 5 ≤ r) (hm : r%6=1) (hk : k=2^r+1)
    (b : ℝ) (hb : b ≤ Real.sqrt k) {n : ℕ} (hn : n ∈ sortedOrders k b)
    (hl : 2*(k*(k-1)+1) < n) :
    ∃ a z : ℕ, k=a*z ∧ n=2*(k*(k-1)+a) ∧
      2*r.minFac+1 ≤ a ∧ 2*r.minFac+1 ≤ z := by
  have hk17 := (two_power_info hr hk).1
  rw [sorted_eq (by omega : 2 ≤ k)] at hn
  obtain ⟨W,fw,G,dg,hc,hg,hg',rfl⟩ := hn
  have := hc.nonempty
  obtain ⟨a,h3,hlt,⟨z,hz⟩,hao,h4,hv,E⟩ := odd_alternatives hr
    (Nat.odd_iff.mpr (by omega)) hk G hg (fun v t hv hz ev => (hg' v t hv hz ev).trans hb) hl
  refine ⟨a,z,hz,hv,large_divisor hr hm hk (by omega) (by omega) ⟨z,hz⟩,?_⟩
  have hz1 : 1 < z := by
    by_contra! h
    interval_cases z <;> omega
  refine large_divisor hr hm hk hz1 ?_ ⟨a,by rw [mul_comm]; exact hz⟩
  rintro rfl
  exact no_third hr hm hk hz hao h4 E

theorem scaled_upper (hr : 5 ≤ r) (hm : r%6=1) (hk : k=2^r+1)
    (b : ℝ) (hb : b ≤ Real.sqrt k) {n : ℕ} (hn : n ∈ sortedOrders k b) :
    n ≤ 2*(k*(k-1)+k/(2*r.minFac+1)) := by
  by_cases hl : 2*(k*(k-1)+1) < n
  · obtain ⟨a,z,hz,hv,_,hz'⟩ := scaled_gap hr hm hk b hb hn hl
    have ha : a ≤ k/(2*r.minFac+1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (hz.symm ▸ Nat.mul_le_mul_left a hz')
    omega
  · have hk' : 2*r.minFac+1 ≤ k := large_divisor hr hm hk
      (by have := (two_power_info hr hk).1; omega)
      (by have := (two_power_info hr hk).1; omega) (dvd_refl k)
    have := (Nat.le_div_iff_mul_le (show 0 < 2*r.minFac+1 by omega)).mpr
      (show 1*(2*r.minFac+1) ≤ k by omega)
    omega

theorem power_lower (hr : 5 ≤ r) (hk : k=2^r+1)
    {b : ℝ} (h1 : Real.sqrt ((k:ℝ)-1) ≤ b) :
    2*(k*(k-1)+1) ∈ sortedOrders k b := by
  have hk17 := (two_power_info hr hk).1
  rw [sorted_eq (show 2 ≤ k by omega)]
  have hpp : IsPrimePow (k-1) := by
    rw [hk,Nat.add_sub_cancel]
    exact Nat.prime_two.isPrimePow.pow (show r ≠ 0 by omega)
  have ht : k-1+1=k := by omega
  have hh := projective_power hpp (b:=b) (by rw [Nat.cast_sub (by omega),Nat.cast_one];exact h1)
  rw [ht,show (k-1)^2+(k-1)+1=k*(k-1)+1 by nlinarith [congrArg (· * (k-1)) ht]] at hh
  exact hh

end
end MooreArithmetic

