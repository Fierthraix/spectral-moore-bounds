module

public import DetCount
import all DetCount

/-!
# The extra restriction at primes dividing x exactly once

The character correlation of r and r+1 is -1, by inverting the
nonzero r. The extra test counts only the failures that pass the
original middle test. The two exceptional residues r=0,-1 enter
the exact formula.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox
open Finset
open scoped Classical

variable (p : ℕ) [Fact p.Prime]

def wideChar (v : ZMod p) : ℝ := (quadraticChar (ZMod p) v:ℤ)

theorem wideChar_sign {v : ZMod p} (hv : v ≠ 0) :
    wideChar p v = 1 ∨ wideChar p v = -1 := by
  rcases quadraticChar_dichotomy hv with h|h <;> simp [wideChar,h]

theorem wideChar_mul (v w : ZMod p) :
    wideChar p (v*w) = wideChar p v * wideChar p w := by
  simp [wideChar,map_mul]

theorem wideChar_zero_sum (hp : p ≠ 2) :
    (∑ r : ZMod p, wideChar p r) = 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ringChar.eq (ZMod p) p]
    exact hp
  unfold wideChar
  rw [← Int.cast_sum,quadraticChar_sum_zero hchar,Int.cast_zero]

theorem wideChar_mixed_sum (hp : p ≠ 2) :
    (∑ r : ZMod p, wideChar p r * wideChar p (r+1)) = -1 := by
  have he (r : ZMod p) : wideChar p r * wideChar p (r+1) =
      wideChar p (r⁻¹+1) - (if r=0 then 1 else 0) := by
    by_cases hr : r=0
    · simp [hr,wideChar]
    rw [ite_eq_right hr,sub_zero,← wideChar_mul,
      show r*(r+1)=r^2*(r⁻¹+1) by field_simp; ring,wideChar_mul]
    simp [wideChar,quadraticChar_sq_one' hr]
  have ht : (∑ r : ZMod p, wideChar p (r⁻¹+1)) = 0 := by
    apply Eq.trans (Equiv.sum_comp ((Equiv.inv (ZMod p)).trans (Equiv.addRight 1)) (wideChar p))
    exact wideChar_zero_sum p hp
  simp only [he,sum_sub_distrib,ht]
  simp

private theorem char_bad {v : ZMod p} (hv : v ≠ 0) :
    2*(if ¬ IsSquare v then (1:ℝ) else 0) = 1 - wideChar p v := by
  by_cases hs : IsSquare v
  · simp [hs,wideChar,(quadraticChar_one_iff_isSquare hv).mpr hs]
  · simp [hs,wideChar,quadraticChar_neg_one_iff_not_isSquare.mpr hs]; norm_num

private theorem char_good {v : ZMod p} (hv : v ≠ 0) :
    2*(if IsSquare v then (1:ℝ) else 0) = 1 + wideChar p v := by
  have h := char_bad p hv
  by_cases hs : IsSquare v <;> simp [hs] at h ⊢ <;> linarith

def wideExtra (e n y u : ZMod p) : ℝ :=
  if ¬IsSquare (n*u*y) ∧ IsSquare (e*y*(u+y)) then 1 else 0

private theorem char_identity (e n : ZMod p) (he : e ≠ 0) (hn : n ≠ 0) (r : ZMod p) :
    4 * wideExtra p e n 1 r =
      1 - wideChar p n * wideChar p r + wideChar p e * wideChar p (r+1) -
      (wideChar p n * wideChar p e)*(wideChar p r * wideChar p (r+1)) -
      (if r=0 then 1+wideChar p e else 0) +
      (if r= -1 then 1-wideChar p (-n) else 0) := by
  by_cases hr : r=0
  · simp [hr,wideExtra,wideChar,IsSquare.zero]
  by_cases hr' : r= -1
  · have hq := char_bad p (neg_ne_zero.mpr hn)
    have hz : wideChar p 0 = 0 := by simp [wideChar]
    rw [hr',ite_eq_right (neg_ne_zero.mpr one_ne_zero),ite_eq_left rfl,neg_add_cancel,hz,
      ← wideChar_mul,mul_neg_one]
    simp only [wideExtra,mul_neg_one,mul_one,neg_add_cancel,mul_zero,IsSquare.zero,and_true]
    linarith
  have h₁ := char_bad p (mul_ne_zero hn hr)
  have h₂ := char_good p (mul_ne_zero he (show r+1 ≠ 0 by
    exact fun h => hr' (eq_neg_of_add_eq_zero_left h)))
  rw [wideChar_mul] at h₁ h₂
  rw [ite_eq_right hr,ite_eq_right hr']
  have hh : 4*wideExtra p e n 1 r =
      (2*(if ¬ IsSquare (n*r) then (1:ℝ) else 0)) *
      (2*(if IsSquare (e*(r+1)) then (1:ℝ) else 0)) := by
    unfold wideExtra
    rw [mul_one,mul_one]
    by_cases h : IsSquare (n*r) <;> by_cases h' : IsSquare (e*(r+1)) <;> norm_num [h,h']
  rw [hh,h₁,h₂]
  ring

theorem wideExtra_sum (e n : ZMod p) (he : e ≠ 0) (hn : n ≠ 0) (hp : p ≠ 2) :
    (∑ r : ZMod p, wideExtra p e n 1 r) =
      ((p:ℝ)+wideChar p n*wideChar p e-wideChar p e-wideChar p (-n))/4 := by
  have ht : (∑ r : ZMod p, wideChar p (r+1)) = 0 :=
    (Equiv.sum_comp (Equiv.addRight 1) (wideChar p)).trans (wideChar_zero_sum p hp)
  have h := sum_congr (s₁:=univ) rfl (fun r _ => char_identity p e n he hn r)
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_add_distrib,
    sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,wideChar_mixed_sum p hp,
    ht,wideChar_zero_sum p hp] at h
  simp [ZMod.card] at h
  linarith

private theorem wideExtra_shift (e n y : ZMod p) (hy : y ≠ 0) (r : ZMod p) :
    wideExtra p e n y (y*r) = wideExtra p e n 1 r := by
  have hs (z : ZMod p) : IsSquare (z*y^2) ↔ IsSquare z :=
    ⟨fun h => IsSquare.of_mul_right (pow_ne_zero _ hy) h (even_two.isSquare_pow _),
      fun h => h.mul (even_two.isSquare_pow _)⟩
  simp only [wideExtra, mul_one,show n*(y*r)*y=n*r*y^2 by ring,
    show e*y*(y*r+y) = e*(r+1)*y^2 by ring,hs]

theorem wideExtra_lift (e n : ZMod p) (he : e ≠ 0) (hn : n ≠ 0)
    (hp : p ≠ 2) (y : ZMod p) (hy : y ≠ 0) :
    (∑ u : R p, wideExtra p e n y (reduce p u)) =
      (p:ℝ)*(((p:ℝ)+wideChar p n*wideChar p e-wideChar p e-wideChar p (-n))/4) := by
  rw [← wideExtra_sum p e n he hn hp,← sum_fiberwise _ (reduce p)]
  have h : (∑ r : ZMod p, wideExtra p e n y r) = ∑ r, wideExtra p e n 1 r := by
    rw [← Equiv.sum_comp (Equiv.mulLeft₀ y hy) (wideExtra p e n y)]
    exact sum_congr rfl fun r _ => wideExtra_shift p e n y hy r
  rw [← h,mul_sum]
  apply sum_congr rfl
  intro z _
  trans ∑ _u ∈ ({u : R p | reduce p u = z} : Finset _), wideExtra p e n y z
  · exact sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2]
  · rw [sum_const,nsmul_eq_mul,fibre]

end MooreDensity.DetBox
end
