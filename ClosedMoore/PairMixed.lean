module
public import Certify
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# The two odd prime class sizes at twice a product of primes
-/

@[expose] public section
namespace SharpMoore.General

private theorem mixed_odd_cancel {K : Type} [Field K] {b : ℕ} {x y : K}
    (hy : y ≠ 0) (hb : Odd b) (hs : IsSquare (x * y^b)) : IsSquare (x*y) := by
  obtain ⟨j,rfl⟩ := hb
  rw [pow_succ',← mul_assoc] at hs
  exact IsSquare.of_mul_right (pow_ne_zero _ hy) hs ((even_two_mul j).isSquare_pow _)

private theorem mixed_cast_ne {s t : ℕ} (hs : s.Prime) (ht : t.Prime)
    (hne : s ≠ t) : (t:ZMod s) ≠ 0 := by
  rw [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_prime ht]
  exact not_or.mpr ⟨hs.ne_one,hne⟩

/-- At class size s the tests at s and t depend only on the parity of (s+1)/2. -/
private theorem mixed_residues {s t k : ℕ} [Fact s.Prime] [Fact t.Prime]
    (hs : s ≠ 2) (ht : t ≠ 2) (hne : s ≠ t) (hk : k = 2*s*t)
    (D : Tests k s (k*(k-1)/s+1)) :
    IsSquare ((-1:ZMod s)^((s+1)/2) * (2*t)) ∧
      IsSquare ((-1:ZMod t)^((s+1)/2) * (-(s:ZMod t))) := by
  have hps : s.Prime := Fact.out
  have hpt : t.Prime := Fact.out
  have hst := mixed_cast_ne hps hpt hne
  have hts := mixed_cast_ne hpt hps hne.symm
  have hs2 : (2:ZMod s) ≠ 0 := by
    simpa using mixed_cast_ne hps Nat.prime_two hs
  have ht2 : (2:ZMod t) ≠ 0 := by
    simpa using mixed_cast_ne hpt Nat.prime_two ht
  have hs1 := hps.one_lt
  have ht1 := hpt.one_lt
  have hok : 1 ≤ k := by rw [hk]; exact Nat.succ_le_of_lt (by positivity)
  let b := 2*t*(k-1)+1
  have hb : k*(k-1)/s+1 = b := by
    rw [show k*(k-1) = s*(2*t*(k-1)) by rw [hk]; ring, Nat.mul_div_cancel_left _ hps.pos]
  rw [hb] at D
  have ho : Odd b := ⟨t*(k-1),by unfold b; ring⟩
  have hos := hps.eq_two_or_odd.resolve_left hs
  have hd : k*(k-1)+s+b = 2*(b*((s+1)/2)) := by
    have he : 2*((s+1)/2) = s+1 := by omega
    rw [← mul_assoc,mul_comm 2 b,mul_assoc,he]
    unfold b
    rw [hk]
    ring
  have hks : (s:ℤ)*(2*t) = k := by rw [hk]; push_cast; ring
  have hkt : (t:ℤ)*(2*s) = k := by rw [hk]; push_cast; ring
  have hds := (D.residue s _ _ hd hks (by
    push_cast
    exact mul_ne_zero hs2 hst)).1
  have hdt := (D.residue t _ _ hd hkt (by
    push_cast
    exact mul_ne_zero ht2 hts)).2 hts
  have hkz : (k:ZMod s) = 0 := by rw [hk]; simp
  have hdb : 1-(b:ZMod s) = 2*t := by
    unfold b
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_sub hok,Nat.cast_one,hkz]
    ring
  rw [pow_mul,ho.neg_one_pow,hdb] at hds
  rw [pow_mul,ho.neg_one_pow] at hdt
  exact ⟨hds,mixed_odd_cancel (neg_ne_zero.mpr hts) ho hdt⟩

/-- For p ≡ 3 and r ≡ 5 modulo 8, neither odd prime can be a class size.
The direct and projected tests would contradict quadratic reciprocity. -/
theorem mixed_exclusions {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp3 : p%8 = 3) (hr5 : r%8 = 5) (hpr : p < r) {a : ℕ} (ha : a=p ∨ a=r)
    (D : Tests (2*p*r) a ((2*p*r)*(2*p*r-1)/a+1)) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hr⟩
  have hp2 : p ≠ 2 := by omega
  have hr2 : r ≠ 2 := by omega
  have reci : IsSquare (p:ZMod r) ↔ IsSquare (r:ZMod p) :=
    ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega : r%4 = 1) hp2
  rcases ha with h|h <;> subst a
  · obtain ⟨hd,ht⟩ := mixed_residues hp2 hr2 hpr.ne rfl D
    have he : Even ((p+1)/2) := Nat.even_iff.mpr (by omega)
    rw [he.neg_one_pow,one_mul] at hd ht
    have hn : IsSquare (-1:ZMod r) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    have hsq : IsSquare (p:ZMod r) := by simpa using hn.mul ht
    have hbad := IsSquare.of_mul_right (mixed_cast_ne hp hr hpr.ne) hd (reci.mp hsq)
    have := (ZMod.exists_sq_eq_two_iff hp2).mp hbad
    omega
  · obtain ⟨hd,ht⟩ := mixed_residues hr2 hp2 hpr.ne' (by ring) D
    have ho : Odd ((r+1)/2) := Nat.odd_iff.mpr (by omega)
    rw [ho.neg_one_pow,← mul_assoc,neg_one_mul] at hd
    rw [ho.neg_one_pow,neg_one_mul,neg_neg] at ht
    have hbad := IsSquare.of_mul_right (mixed_cast_ne hr hp hpr.ne') hd (reci.mpr ht)
    have := (ZMod.exists_sq_eq_neg_two_iff hr2).mp hbad
    omega

end SharpMoore.General

