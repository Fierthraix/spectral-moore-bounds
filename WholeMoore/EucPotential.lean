module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Telescoping over Euclidean quotients

At a node with coefficients c,d, a division of quotient t leads to
(t*c+d,c). The difference between the parent potential and the total
child potential pays for the early-exit term at quotient at least L.
-/

@[expose] public section
namespace MooreDensity.DetBox
noncomputable section
open Finset

def potential (c d : ℕ) : ℝ := 1/((c:ℝ)*(c+d))

private theorem potential_sum_aux (c d L : ℕ) (hc : d ≤ c) (hd : 1 ≤ d) (hL : 1 ≤ L) :
    (∑ t ∈ Ico 1 L, potential (t*c+d) c) =
      potential c d - 1/((c:ℝ)*(L*c+d)) := by
  induction L,hL using Nat.le_induction with
  | base => simp [potential]
  | succ L hL ih =>
    have hcp : 0 < (c:ℝ) := by exact_mod_cast (show 0 < c by omega)
    have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
    rw [sum_Ico_succ_top hL,ih]
    unfold potential
    push_cast
    field_simp
    ring

theorem potential_sum (c d L : ℕ) (hc : d ≤ c) (hd : 1 ≤ d) (hL : 2 ≤ L) :
    (∑ t ∈ Ico 1 L, potential (t*c+d) c) =
      potential c d - 1/((c:ℝ)*(L*c+d)) :=
  potential_sum_aux c d L hc hd (by omega)

theorem potential_bound (c d L : ℕ) (hc : d ≤ c) (hd : 1 ≤ d) (hL : 2 ≤ L) :
    (∑ t ∈ Ico 1 L, potential (t*c+d) c) ≤
      (1-(1:ℝ)/L)*potential c d := by
  have hcp : 0 < (c:ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hlp : 0 < (L:ℝ) := by linarith
  rw [potential_sum c d L hc hd hL,sub_mul,one_mul]
  apply sub_le_sub_left
  unfold potential
  field_simp
  nlinarith

theorem potential_step (c d L m N : ℕ) (C ε : ℝ)
    (hc : d ≤ c) (hd : 1 ≤ d) (hL : 2 ≤ L) (hC : 0 ≤ C) (hε : 0 ≤ ε) :
    ε*(N:ℝ)^2/(2*L*(c:ℝ)^2) +
      (∑ t ∈ Ico 1 L, (ε + C*(1-(1:ℝ)/L)^m)*(N:ℝ)^2*potential (t*c+d) c) ≤
        (ε + C*(1-(1:ℝ)/L)^(m+1))*(N:ℝ)^2*potential c d := by
  let q := 1-(1:ℝ)/L
  have hcp : 0 < (c:ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hdc : (d:ℝ) ≤ c := by exact_mod_cast hc
  have hl : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hlp : 0 < (L:ℝ) := by linarith
  have hq : 0 ≤ q := by unfold q; field_simp; linarith
  have he : 1/(2*L*(c:ℝ)^2) +
      (∑ t ∈ Ico 1 L, potential (t*c+d) c) ≤ potential c d := by
    rw [potential_sum c d L hc hd hL, add_sub_left_comm]
    have h : 1/(2*L*(c:ℝ)^2) ≤ 1/((c:ℝ)*(L*c+d)) := by
      field_simp
      nlinarith
    linarith
  have ha := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ε*(N:ℝ)^2)
  have hb := mul_le_mul_of_nonneg_left (potential_bound c d L hc hd hL)
    (by positivity : 0 ≤ C*q^m*(N:ℝ)^2)
  rw [← mul_sum,pow_succ (1-(1:ℝ)/L)]
  unfold q at hb
  rw [show ε*(N:ℝ)^2/(2*L*(c:ℝ)^2) = ε*(N:ℝ)^2*(1/(2*L*(c:ℝ)^2)) by ring]
  linarith only [ha,hb]

end
end MooreDensity.DetBox

