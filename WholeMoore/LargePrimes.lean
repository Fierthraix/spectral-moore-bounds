module

public import Orthogonal
public import Mathlib.Algebra.Field.ZMod

/-!
# One-coordinate sieve for large primes

Every local condition excludes a single residue of v. When a prime divides u,
a finite family of auxiliary shifts suffices to cover all actual prime pairs.
-/

@[expose] public section

namespace MooreDensity

open Finset

/-- Forbidden residue for the large-prime sieve, with auxiliary shift t. -/
def bigB (t u v p : ℕ) : ℝ :=
  if p ∣ u then
    if v ≡ t [MOD p] then 1 else 0
  else
    if 2 * u * v ≡ 1 [MOD p] then 1 else 0

theorem bigB_per (t u p v v' : ℕ) (h : v ≡ v' [MOD p]) :
    bigB t u v p = bigB t u v' p := by
  have h₁ : v ≡ t [MOD p] ↔ v' ≡ t [MOD p] :=
    ⟨fun e => h.symm.trans e, fun e => h.trans e⟩
  have h₂ : 2 * u * v ≡ 1 [MOD p] ↔ 2 * u * v' ≡ 1 [MOD p] :=
    ⟨fun e => (h.mul_left (2 * u)).symm.trans e, fun e => (h.mul_left (2 * u)).trans e⟩
  simp only [bigB, h₁, h₂]

theorem bigB_bit (t u p v : ℕ) : bigB t u v p = 0 ∨ bigB t u v p = 1 := by
  unfold bigB
  split <;> split <;> simp

private theorem bigB_residue (t u p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    ∃ r < p, ∀ v < p, bigB t u v p = if v = r then 1 else 0 := by
  by_cases h : p ∣ u
  · refine ⟨t % p, Nat.mod_lt _ hp.pos, fun v hv => ?_⟩
    simp only [bigB, h, ite_true, Nat.ModEq, Nat.mod_eq_of_lt hv]
  · let _ : Fact p.Prime := ⟨hp⟩
    let a : ZMod p := ↑(2 * u)
    have ha : a ≠ 0 := by
      intro e
      have hdiv := (ZMod.natCast_eq_zero_iff (2 * u) p).mp e
      have h2 : p ∣ 2 := (hp.dvd_mul.mp hdiv).resolve_right h
      exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) h2)
    refine ⟨a⁻¹.val, ZMod.val_lt _, fun v hv => ?_⟩
    have iff_v : 2 * u * v ≡ 1 [MOD p] ↔ v = a⁻¹.val := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one]
      change a * (v : ZMod p) = 1 ↔ _
      constructor
      · intro e
        have he : (v : ZMod p) = a⁻¹ :=
          mul_left_cancel₀ ha (e.trans (mul_inv_cancel₀ ha).symm)
        have hv' := congrArg ZMod.val he
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hv] at hv'
      · intro e
        rw [e, ZMod.natCast_zmod_val, mul_inv_cancel₀ ha]
    simp only [bigB, h, ite_false, iff_v]

theorem bigB_mean (t u p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    (∑ v ∈ range p, bigB t u v p) = (p : ℝ) * (1 / (p : ℝ)) := by
  obtain ⟨r, hr, hs⟩ := bigB_residue t u p hp hp2
  have hsum : (∑ v ∈ range p, bigB t u v p) =
      ∑ v ∈ range p, if v = r then (1 : ℝ) else 0 :=
    sum_congr rfl fun v hv => hs v (mem_range.mp hv)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hsum, sum_ite_eq', ite_eq_left (mem_range.mpr hr), one_div, mul_inv_cancel₀ hp0]

private theorem prime_product_dvd (S : Finset ℕ) (u : ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ p ∣ u) : (∏ p ∈ S, p) ∣ u := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    have hh := hp p (mem_insert_self _ _)
    have hs : ∀ r ∈ S, r.Prime ∧ r ∣ u := fun r hr => hp r (mem_insert_of_mem hr)
    have hc : p.Coprime (∏ r ∈ S, r) := by
      apply Nat.Coprime.prod_right
      intro r hr
      exact (Nat.coprime_primes hh.1 (hs r hr).1).mpr (fun e => h (e ▸ hr))
    rw [prod_insert h]
    exact hc.mul_dvd_of_dvd_of_dvd hh.2 (ih hs)

/-- If every prime is large, only a bounded number of them can divide u. -/
theorem few_large_divisors {U u N : ℕ} (P : Finset ℕ) (hu : 0 < u) (hU : u < U)
    (hN : 0 < N) (hp : ∀ p ∈ P, p.Prime ∧ U ≤ p ^ N) :
    (P.filter (fun p => p ∣ u)).card < N := by
  let S := P.filter (fun p => p ∣ u)
  have hs (p : ℕ) (h : p ∈ S) : p.Prime ∧ p ∣ u :=
    ⟨(hp p (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
  by_contra! h
  have hcard : N ≤ S.card := h
  have hn : S.Nonempty := card_pos.mp (hN.trans_le hcard)
  let m := S.min' hn
  have hm : m ∈ S := min'_mem S hn
  have hlow : m ^ S.card ≤ ∏ p ∈ S, p := by
    rw [← prod_const]
    exact prod_le_prod fun p hps => min'_le S p hps
  have := calc
    U ≤ m ^ N := (hp m (mem_filter.mp hm).1).2
    _ ≤ m ^ S.card := Nat.pow_le_pow_right (hs m hm).1.pos hcard
    _ ≤ ∏ p ∈ S, p := hlow
    _ ≤ u := Nat.le_of_dvd hu (prime_product_dvd S u hs)
  exact (not_le_of_gt hU) this

/-- One of N shifts avoids every auxiliary restriction at once. -/
theorem bigB_shift {U u v N : ℕ} (P : Finset ℕ) (hu : 0 < u) (hU : u < U)
    (hN : 0 < N) (hq : (2 * u * v - 1).Prime)
    (hp : ∀ p ∈ P, p.Prime ∧ N ≤ p ∧ U ≤ p ^ N ∧ p < 2 * u * v - 1) :
    ∃ t ∈ range N, ∀ p ∈ P, bigB t u v p = 0 := by
  let S := P.filter (fun p => p ∣ u)
  let T := S.image (fun p => v % p)
  have hs : S.card < N := few_large_divisors P hu hU hN
    (fun p h => ⟨(hp p h).1, (hp p h).2.2.1⟩)
  have ht : T.card < (range N).card := by rw [card_range]; exact card_image_le.trans_lt hs
  obtain ⟨t, htN, htT⟩ := not_subset.mp (fun he => (not_le_of_gt ht) (card_le_card he))
  refine ⟨t, htN, fun p h => ?_⟩
  obtain ⟨hprime, hnp, _, hlt⟩ := hp p h
  by_cases hd : p ∣ u
  · have hbad : ¬v ≡ t [MOD p] := by
      intro hc
      have he : v % p = t % p := hc
      rw [Nat.mod_eq_of_lt ((mem_range.mp htN).trans_le hnp)] at he
      exact htT (mem_image.mpr ⟨p, mem_filter.mpr ⟨h, hd⟩, he⟩)
    simp [bigB, hd, hbad]
  · have hbad : ¬2 * u * v ≡ 1 [MOD p] := by
      intro hc
      have hdvd : p ∣ 2 * u * v - 1 :=
        (Nat.modEq_iff_dvd' (by omega : 1 ≤ 2 * u * v)).mp hc.symm
      exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hprime hq).mp hdvd)
    simp [bigB, hd, hbad]

/-- A fixed finite cover for the cutoff in the two-sieve estimate. -/
theorem bigB_cover {U u v : ℕ} (P : Finset ℕ) (hu : 0 < u) (hU : u < U)
    (hq : (2 * u * v - 1).Prime)
    (hp : ∀ p ∈ P, p.Prime ∧ 4001 < p ∧ U ≤ p ^ 4000 ∧ p < 2 * u * v - 1) :
    ∃ t ∈ range 4001, ∀ p ∈ P, bigB t u v p = 0 := by
  obtain ⟨t, ht, ha⟩ := bigB_shift (N := 4000) P hu hU (by decide) hq
    (fun p h => ⟨(hp p h).1, (by have := (hp p h).2.1; omega), (hp p h).2.2⟩)
  exact ⟨t, mem_range.mpr ((mem_range.mp ht).trans (by decide)), ha⟩

end MooreDensity
