module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The real-variable step for a gap below the diameter-two Moore bound
-/

@[expose] public section
namespace MooreGap
noncomputable section

def q (k x : ℝ) := x^2 + x - k + 1

theorem family_gap {n k l t r e : ℝ}
    (hk : 2 ≤ k) (hl : 0 < l) (hq : q k l = 0)
    (hr : r = k^2+1-n) (hp : 0 < r) (he : n*e = (k+l+1)*r)
    (he0 : 0 ≤ e)
    (hrow : 2*r ≤ (k+t)*e)
    (hstrict : 0 ≤ q k (-t) → r + q k (-t) < (k+t)*e) :
    4*n < (k+l+1)*(3*k-l+1) := by
  by_contra! hn
  let s := (k-l+1)/2
  let d := k+l+1
  have hd : 0 < d := by unfold d; linarith
  have hlk : l < k := by unfold q at hq; nlinarith [sq_nonneg l]
  have hs : 0 < s := by unfold s; linarith
  have hbase : d*(k+s) ≤ 2*n := by unfold d s; linarith
  have hr0 : r ≤ q k (-s) := by
    unfold q at hq ⊢
    unfold s
    linarith
  have hs1 : 1 < s := by
    unfold q at hr0
    nlinarith
  have hupper : (k+s)*e ≤ 2*r := by
    apply le_of_mul_le_mul_left _ hd
    calc
      d*((k+s)*e) = d*(k+s)*e := by ring
      _ ≤ 2*n*e := mul_le_mul_of_nonneg_right hbase he0
      _ = d*(2*r) := by unfold d; linarith
  have hepos : 0 < e := lt_of_le_of_ne he0 (by
    intro h
    rw [← h,mul_zero] at hrow
    linarith)
  have hst : s ≤ t := by
    have := le_of_mul_le_mul_right (hupper.trans hrow) hepos
    linarith
  have hsmall : e < 2*s-1 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ k+s by linarith)
    unfold q at hr0
    nlinarith [mul_pos (show 0 < k by linarith) (show 0 < 2*s-1 by linarith)]
  have hcomp : (t-s)*e ≤ q k (-t) - q k (-s) := by
    unfold q
    nlinarith [mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ s+t-1-e by linarith)]
  have hem := mul_nonneg (sub_nonneg.mpr hst) he0
  have hqpos : 0 ≤ q k (-t) := by linarith
  linarith [hstrict hqpos]

theorem sign {k l x : ℝ} (hl : q k l = 0) (hx : x ≤ l) :
    0 ≤ -(x+l+1)*q k x := by
  have e : q k x = (x-l)*(x+l+1) := by unfold q at *; linarith
  rw [e]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (x+l+1))]

theorem strict_sign {k l t x : ℝ} (hl : q k l = 0) (hx : x ≤ l) (ht : -t ≤ x)
    (hb : 0 ≤ q k (-t)) (hn : q k x < 0) :
    0 < -(x+t)*(x+l+1)*q k x := by
  have hp : -t < x := lt_of_le_of_ne ht (by rintro rfl; linarith)
  have he : q k x = (x-l)*(x+l+1) := by unfold q at *; linarith
  have hx' : 0 < x+l+1 := by
    by_contra! h
    have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx) h
    linarith
  have := mul_pos (mul_pos (show 0 < x+t by linarith) hx') (neg_pos.mpr hn)
  linarith

end
end MooreGap
