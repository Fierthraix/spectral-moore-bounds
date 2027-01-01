module

public import FixedJump
public import SharpTail
public import BaerGap

/-!
# Universal endpoint gap and prime frequencies of nontop jumps
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open SharpMoore.General MooreGeometry Filter
open scoped Classical Topology

/-- At the endpoint the maximum either attains the universal bound or misses it
by at least twice the least h for which h(h+1) ≥ 2k. This holds at all degrees k ≥ 17. -/
theorem upper_gap {k n : ℕ} (hk : 17 ≤ k)
    (hm : IsGreatest (sortedOrders k (Real.sqrt k)) n) :
    n = 2*k^2 ∨ ∃ h : ℕ, n+2*h ≤ 2*k^2 ∧ 2*k ≤ h*(h+1) := by
  rw [sorted_eq (by omega)] at hm
  exact upper_jump hk hm

theorem class_upper {a : ℕ} (ha : 1<a) :
    limsup (primeRatio (classJump a)) atTop ≤ ((4*a).totient:ℝ)⁻¹ := by
  have hl : Tendsto (primeRatio (fun q => 4*a ∣ q+1)) atTop (𝓝 ((4*a).totient:ℝ)⁻¹) := by
    convert shifted_prime_ratio (4*a) (by omega) using 1
    funext X
    unfold primeRatio
    have hf : @Finset.filter ℕ (fun q => 4*a ∣ q+1) (fun _ => Classical.propDecidable _)
        X.primesLE = X.primesLE.filter (fun q => 4*a ∣ q+1) := by
      ext q
      simp
    rw [hf]
  rw [← hl.limsup_eq]
  exact transfer_upper (fun _ hp h he hj => (classJump_forces hp h he hj).2.2)

theorem square_class_upper {d : ℕ} (hd : 1 < d) (ho : Odd d) :
    limsup (primeRatio (classJump (d^2))) atTop ≤ (2*((d^2).totient:ℝ))⁻¹ := by
  have hc : Nat.Coprime 4 (d^2) := by
    rw [show 4=2^2 by decide]
    exact ((Nat.coprime_two_left.mpr ho).pow_left 2).pow_right 2
  have h := class_upper (a:=d^2) (by nlinarith)
  rw [Nat.totient_mul hc,show Nat.totient 4=2 by decide,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h

theorem large_jump_upper (Y : ℕ) (hY : 1 ≤ Y) :
    limsup (primeRatio (LargeJump Y)) atTop ≤ 4/((Y:ℝ)+1) :=
  (jump_tail Y hY).trans (sharp_tail Y)

end
end MooreDensity

