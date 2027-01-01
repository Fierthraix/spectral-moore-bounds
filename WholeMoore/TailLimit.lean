module

public import TailBound
public import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Uniform disappearance of every growing square-divisor tail

All constants are explicit. No rate of growth is imposed on the
cutoff, which need not be monotone.
-/

@[expose] public section
noncomputable section
namespace MooreDensity

open Finset Filter Asymptotics Real
open scoped Classical Topology

def eighthRoot (X : ℕ) := X.sqrt.sqrt.sqrt

theorem eighth_lower (X : ℕ) : (eighthRoot X)^8 ≤ X := by
  have h (n : ℕ) : n.sqrt^2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
  unfold eighthRoot
  rw [show 8=2*2*2 by decide,pow_mul,pow_mul]
  exact (Nat.pow_le_pow_left ((Nat.pow_le_pow_left (h X.sqrt.sqrt) 2).trans
    (h X.sqrt)) 2).trans (h X)

theorem eighth_upper (X : ℕ) : X < (eighthRoot X + 1)^8 := by
  have h (n : ℕ) : n+1 ≤ (n.sqrt+1)^2 := Nat.lt_succ_sqrt' n
  unfold eighthRoot
  rw [show 8=2*2*2 by decide,pow_mul,pow_mul]
  exact (Nat.lt_succ_sqrt' X).trans_le (Nat.pow_le_pow_left
    ((h X.sqrt).trans (Nat.pow_le_pow_left (h X.sqrt.sqrt) 2)) 2)

theorem eighth_tendsto : Tendsto eighthRoot atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b^8)] with X hX
  by_contra! hn
  exact (eighth_upper X).not_ge ((Nat.pow_le_pow_left (show eighthRoot X + 1 ≤ b from hn) 8).trans hX)

private theorem scaled_small {e x : ℝ} (he : 1 ≤ e) (hx : 1<x)
    (h8 : e^8 ≤ x) (hl : log x ≤ 8*e) :
    (e + 2*e^6) * log x / x ≤ 24/e := by
  have he0 : 0 < e := by linarith
  have hx0 : 0 < x := by linarith
  have h6 : e ≤ e^6 := le_self_pow₀ he (by decide)
  apply (div_le_div_iff₀ hx0 he0).mpr
  calc
    _ ≤ (3*e^6)*(8*e)*e :=
      mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hl (log_pos hx).le
        (by positivity)) he0.le
    _ = 24*e^8 := by ring
    _ ≤ 24*x := by gcongr

private theorem scaled_large {e x : ℝ} (he : 1 ≤ e) (hx : 1<x)
    (hl : log x ≤ 8*e) :
    (x+1)*(2/(e^2+1)) * log x / x ≤ 32/e := by
  have he0 : 0 < e := by linarith
  have hx0 : 0 < x := by linarith
  have hq : 2/(e^2+1) ≤ 2/e^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  calc
    _ ≤ (2*x)*(2/e^2)*(8*e)/x := by
      have hlog := log_pos hx
      have hxx : x+1 ≤ 2*x := by linarith
      gcongr
    _ = 32/e := by field_simp; ring

/-- An explicit estimate on the prime scale, uniform in both parameters. -/
theorem square_tail_scaled {X : ℕ} (hX : 1<X) (Y : ℕ) :
    ((squareTail X Y).card:ℝ) * log X / X ≤
      576/((Y:ℝ)+1) + 56/(eighthRoot X:ℝ) := by
  let E := eighthRoot X
  have hE : 0 < E := by
    have h := eighth_upper X
    by_contra! he
    rw [show eighthRoot X = 0 by exact Nat.eq_zero_of_le_zero he] at h
    norm_num at h
    omega
  have he : (1:ℝ) ≤ E := by exact_mod_cast hE
  have hx : (1:ℝ) < X := by exact_mod_cast hX
  have h8 : (E:ℝ)^8 ≤ X := by exact_mod_cast eighth_lower X
  have hl : log X ≤ 8*(E:ℝ) := by
    have h := log_le_log (show (0:ℝ)<X by positivity)
      (show (X:ℝ) ≤ ((E:ℝ)+1)^8 by exact_mod_cast (eighth_upper X).le)
    rw [log_pow] at h
    have h' := log_le_sub_one_of_pos (show (0:ℝ)<E+1 by positivity)
    push_cast at h
    linarith
  have hlog := log_pos hx
  have h := square_tail_bound hX hE (eighth_lower X) (eighth_upper X) Y
  have hg := scaled_small he hx h8 hl
  have hh := scaled_large he hx hl
  have hc : 144*((X:ℝ)/log X)*(4/((Y:ℝ)+1)) * log X / X = 576/((Y:ℝ)+1) := by
    field_simp
    ring
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hlog.le)
    (show (0:ℝ) ≤ X by positivity)).trans
  change _ ≤ 576/((Y:ℝ)+1) + 56/(E:ℝ)
  simp only [div_eq_mul_inv] at hg hh hc ⊢
  linarith only [hg,hh,hc]

theorem square_tail_tendsto {T : ℕ → ℕ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun X : ℕ => ((squareTail X (T X)).card:ℝ) * log X / X)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun X : ℕ => (T X:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun X : ℕ => (T X:ℝ))
      (fun X => le_add_of_nonneg_right zero_le_one) (tendsto_natCast_atTop_atTop.comp hT)
  have he : Tendsto (fun X : ℕ => (eighthRoot X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp eighth_tendsto
  have h := ((tendsto_const_nhds (x:=(576:ℝ))).div_atTop ht).add
    ((tendsto_const_nhds (x:=(56:ℝ))).div_atTop he)
  rw [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_gt_atTop 1] with X hX
    have := log_pos (show (1:ℝ) < X by exact_mod_cast hX)
    positivity
  · filter_upwards [eventually_gt_atTop 1] with X hX
    exact square_tail_scaled hX (T X)

theorem square_tail_little {T : ℕ → ℕ} (hT : Tendsto T atTop atTop) :
    (fun X : ℕ => ((squareTail X (T X)).card : ℝ)) =o[atTop]
      (fun X : ℕ => (X:ℝ)/log X) := by
  apply (isLittleO_iff_tendsto' ?_).mpr
  · simpa only [div_div_eq_mul_div] using square_tail_tendsto hT
  · filter_upwards [eventually_gt_atTop 1] with X hX
    have hl := log_pos (show (1:ℝ)<X by exact_mod_cast hX)
    exact fun h => ((div_pos (by positivity : 0 < (X:ℝ)) hl).ne' h).elim

theorem square_tail_ratio {T : ℕ → ℕ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun X : ℕ => ((squareTail X (T X)).card:ℝ) / X.primeCounting)
      atTop (𝓝 0) := by
  have hπ : (fun X : ℕ => (X:ℝ)/log X) ~[atTop] (fun X : ℕ => (X.primeCounting:ℝ)) := by
    simpa only [Function.comp_def,Nat.floor_natCast] using
      Nat.isEquivalent_primeCounting.symm.comp_tendsto tendsto_natCast_atTop_atTop
  exact ((square_tail_little hT).trans_isEquivalent hπ).tendsto_div_nhds_zero

end MooreDensity
end
