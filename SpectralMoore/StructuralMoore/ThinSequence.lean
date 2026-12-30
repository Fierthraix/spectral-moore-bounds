module

public import GapScale
/-!
# A subsequence with arbitrarily small excess on the k / log k scale
-/

@[expose] public section
namespace MooreArithmetic
noncomputable section
open Matrix SharpMoore SharpMoore.General


variable {B r p z k : ℕ}

theorem progression_factor (hr : 5 ≤ r) (hp : r.Prime)
    (he : r ≡ 1 [MOD (B+6).factorial]) (hk : k=2^r+1)
    (hz : 1 < z) (hn : z ≠ 3) (hd : z ∣ k) : B*r+1 ≤ z := by
  have hm : r%6=1 := he.of_dvd (Nat.dvd_factorial (by decide : 0 < 6) (by omega))
  obtain ⟨p,hp',hpz,hp3⟩ := other_factor hm hk hz hn hd
  obtain ⟨d,hd2,hdr,hdp⟩ := cofactor_prime hr (Nat.odd_iff.mpr (by omega)) hk hp'
    (dvd_trans hpz hd) hp3
  have hrd := ((Nat.dvd_prime hp).mp hdr).resolve_left (by omega)
  subst d
  obtain ⟨t,ht⟩ := dvd_trans (show r ∣ 2*r from dvd_mul_left _ _) hdp
  have h1 := hp'.two_le
  have ht0 : 0 < t := by
    by_contra! h
    have : t = 0 := by omega
    simp [this] at ht
    omega
  have htB : B < t := by
    by_contra! h
    have hf : t+1 ∣ (B+6).factorial := Nat.dvd_factorial (by omega) (by omega)
    have ht' := ((he.of_dvd hf).mul_left t).add_right 1
    rw [mul_one, mul_comm t, ← ht, Nat.sub_add_cancel (by omega)] at ht'
    have htp := (ht'.dvd_iff (dvd_refl (t+1))).mpr (dvd_refl _)
    have hneq := ((Nat.dvd_prime hp').mp htp).resolve_left (by omega)
    have := Nat.mul_le_mul_right t hr
    omega
  have hpz' := Nat.le_of_dvd (show 0 < z by omega) hpz
  rw [mul_comm B]
  have := Nat.mul_le_mul_left r (le_of_lt htB)
  omega

/-- For every desired factor B there are arbitrarily large prime exponents
r for which even the full interval has excess at most 2 floor(k/(Br+1))
over 2k(k−1). There is no assumption on the factorization of the degree. -/
theorem thin_sequence (B N : ℕ) :
    ∃ r : ℕ, N < r ∧ r.Prime ∧ r%6=1 ∧
      let k : ℕ := 2^r+1
      ∀ b : ℝ, Real.sqrt ((k:ℝ)-1) ≤ b → b ≤ Real.sqrt k →
        2*(k*(k-1)+1) ∈ sortedOrders k b ∧
        ∀ n ∈ sortedOrders k b, n ≤ 2*(k*(k-1)+k/(B*r+1)) := by
  obtain ⟨r,hp,hl,he⟩ := Nat.exists_prime_gt_modEq_one (k:=(B+6).factorial)
    (N+5) (Nat.factorial_pos _).ne'
  have hm : r%6=1 := he.of_dvd (Nat.dvd_factorial (by decide : 0 < 6) (by omega))
  have hr : 5 ≤ r := by omega
  refine ⟨r,by omega,hp,hm,?_⟩
  let k : ℕ := 2^r+1
  have hk : k=2^r+1 := rfl
  have hk17 := (two_power_info hr hk).1
  intro _ b h1 h2
  refine ⟨power_lower hr hk h1,?_⟩
  intro n hn
  by_cases hlt : 2*(k*(k-1)+1) < n
  · obtain ⟨a,z,hz,hv,_,hz'⟩ := scaled_gap hr hm hk b h2 hn hlt
    rw [hp.minFac_eq] at hz'
    have ht := progression_factor hr hp he hk (z:=z) (by omega) (by omega)
      ⟨a,by rw [mul_comm];exact hz⟩
    have ha : a ≤ k/(B*r+1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (hz.symm ▸ Nat.mul_le_mul_left a ht)
    change n ≤ 2*(k*(k-1)+k/(B*r+1))
    omega
  · have hh := progression_factor hr hp he hk (z:=k) (by omega) (by omega) (dvd_refl k)
    have := (Nat.le_div_iff_mul_le (show 0 < B*r+1 by omega)).mpr
      (show 1*(B*r+1) ≤ k by omega)
    change n ≤ 2*(k*(k-1)+k/(B*r+1))
    omega

end
end MooreArithmetic

