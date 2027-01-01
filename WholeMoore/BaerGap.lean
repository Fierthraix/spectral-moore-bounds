module

public import BaerGraph
public import PlaneDeletion

/-!
# A universal jump gap at the spectral endpoint

For every k ≥ 17 a maximum strictly smaller than 2k² falls short by at least
2h, where h(h+1) ≥ 2k. In particular the Baer parameter cannot maximize.
-/

@[expose] public section

namespace MooreGeometry

open SharpMoore ProjectiveMoore

variable {k a n : ℕ}

private theorem excess_multiplier (hd : a ∣ k * (k-1)) (ha : 1 ≤ a)
    (hl : a < k - 1) (hn : (k-a)^2 ≠ k) :
    ∃ m : ℕ, 2 ≤ m ∧ (k-a) * (k-a-1) = a * m := by
  let r := k - a
  have hr : 2 ≤ r := by unfold r; omega
  have he : k ≡ r [MOD a] := by
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (by unfold r; omega), show k - r = a by unfold r; omega]
  have hmul : a ∣ r * (r - 1) := by
    have he' := he.sub (by omega : 1 ≤ k) (by omega : 1 ≤ r)
      (show 1 ≡ 1 [MOD a] from rfl)
    exact Nat.modEq_zero_iff_dvd.mp ((he.mul he').symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  obtain ⟨m,hm⟩ := hmul
  refine ⟨m, ?_, hm⟩
  by_contra! hsmall
  have hpos : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
  have hmpos : 0 < m := by
    by_contra! hz
    rw [show m = 0 by omega, mul_zero] at hm
    exact hpos.ne' hm
  have hm1 : m = 1 := by omega
  rw [hm1, mul_one] at hm
  have hr1 : r-1+1=r := by omega
  have hrk : r + a = k := by unfold r; omega
  apply hn
  change r ^ 2 = k
  nlinarith [congrArg (fun t => r * t) hr1]

/-- For any order above 2k(k−1), failure of the affine plane condition
forces the complementary quotient multiplier to be at least two. -/
theorem gap_parameter (hk : 17 ≤ k) (hn : 2 * (k * (k-1)) < n)
    (hg : n ∈ attainable k (Real.sqrt k)) (hplane : ¬AffineBlocks k) :
    ∃ a m : ℕ, 1 ≤ a ∧ a < k-1 ∧ n = 2 * (k * (k-1) + a) ∧
      2 ≤ m ∧ (k-a) * (k-a-1) = a * m := by
  have hclass : ∃ a, 1 ≤ a ∧ a ≤ k ∧ a ∣ k*(k-1) ∧ n = 2 * (k*(k-1)+a) := by
    obtain ⟨V,fv,G,dg,hc,hr,hs,rfl⟩ := hg
    have := hc.nonempty
    exact order_spectrum G k hk hr hs hn
  obtain ⟨a,ha,hle,hd,he⟩ := hclass
  have hK : k * (k-1) + k = k ^ 2 := by
    have hk' : k - 1 + 1 = k := by omega
    nlinarith [congrArg (fun u => k * u) hk']
  have hlow : a < k - 1 := by
    by_contra! ht
    by_cases h : a = k
    · apply hplane
      apply of_top hk
      rwa [← show n = 2 * k ^ 2 by omega]
    · apply hplane
      apply of_penultimate hk
      rwa [← show n = 2 * (k ^ 2 - 1) by omega]
  have hns : (k-a)^2 ≠ k := by
    intro h
    apply hplane
    apply of_baer hk ha hle h
    rwa [← he]
  obtain ⟨m,hm,he'⟩ := excess_multiplier hd ha hlow hns
  exact ⟨a,m,ha,hlow,he,hm,he'⟩

/-- Explicit upper bound conditional only on absence of a plane of order k. -/
theorem no_plane_gap (hk : 17 ≤ k) (hg : n ∈ attainable k (Real.sqrt k))
    (hplane : ¬AffineBlocks k) :
    ∃ h : ℕ, n + 2 * h ≤ 2 * k ^ 2 ∧ 2 * k ≤ h * (h + 1) := by
  have hK : k * (k-1) + k = k ^ 2 := by
    have hk' : k - 1 + 1 = k := by omega
    nlinarith [congrArg (fun u => k * u) hk']
  by_cases hn : 2 * (k*(k-1)) < n
  · obtain ⟨a, m, ha, hl, he, hm, he'⟩ := gap_parameter hk hn hg hplane
    refine ⟨k-a, by omega, ?_⟩
    have h1 : k-a-1+1 = k-a := by omega
    have h2 : k-a+a = k := by omega
    have h3 := Nat.mul_le_mul_left a hm
    nlinarith [congrArg (fun u => (k-a) * u) h1]
  · exact ⟨k, by omega, by nlinarith⟩

/-- A nontop maximum must jump down at least this far, unconditionally. -/
theorem upper_jump (hk : 17 ≤ k) (hm : IsGreatest (attainable k (Real.sqrt k)) n) :
    n = 2 * k ^ 2 ∨ ∃ h : ℕ, n + 2 * h ≤ 2 * k ^ 2 ∧ 2 * k ≤ h * (h + 1) := by
  by_cases hp : AffineBlocks k
  · exact Or.inl (hm.unique ((maximum_iff_penultimate hk).mpr ((penultimate_iff hk).mpr hp)))
  · exact Or.inr (no_plane_gap hk hm.1 hp)

end MooreGeometry
