module

public import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination

/-!
# Canonical coordinates for a determinant-one matrix

For each primitive row (r,s), Bézout's identity gives an initial
opposite row with the required determinant. Reduce its first coordinate
to [0,r). Every positive opposite row is then recovered from its
nonnegative quotient by r. We use integers for the seed, since its
second coordinate may be negative when r = 1.
-/

@[expose] public section
namespace MooreDensity.DetBox

def rawA (flip : Bool) (r s : ℕ) : ℤ :=
  -(if flip then -1 else 1) * Nat.gcdB r s

def seedA (flip : Bool) (r s : ℕ) : ℤ :=
  rawA flip r s % (r:ℤ)

def seedB (flip : Bool) (r s : ℕ) : ℤ :=
  (if flip then -1 else 1) * Nat.gcdA r s - (rawA flip r s / (r:ℤ)) * s

theorem seed_gcd (flip : Bool) (r s : ℕ) :
    (r:ℤ)*seedB flip r s - (s:ℤ)*seedA flip r s = (if flip then -1 else 1) * (r.gcd s:ℤ) := by
  have hg := Nat.gcd_eq_gcd_ab r s
  have he := Int.emod_add_mul_ediv (rawA flip r s) (r:ℤ)
  unfold seedB seedA
  rw [show rawA flip r s % (r:ℤ) =
    rawA flip r s - (r:ℤ)*(rawA flip r s / (r:ℤ)) by omega]
  unfold rawA
  linear_combination -(if flip then (-1:ℤ) else 1) * hg

theorem seed_det (flip : Bool) (r s : ℕ) (hc : r.Coprime s) :
    (r:ℤ)*seedB flip r s - (s:ℤ)*seedA flip r s = if flip then -1 else 1 := by
  rw [seed_gcd, hc.gcd_eq_one, Int.natCast_one, mul_one]

private theorem row_aux (flip : Bool) (r s a b : ℕ) (hr : 0 < r)
    (h : (r:ℤ)*b - (s:ℤ)*a = if flip then -1 else 1) :
    seedA flip r s + (↑(a/r:ℕ):ℤ)*r = a ∧
    seedB flip r s + (↑(a/r:ℕ):ℤ)*s = b := by
  have hc : r.Coprime s := by
    have hd : (↑(r.gcd s):ℤ) ∣ (r:ℤ)*b - (s:ℤ)*a :=
      Int.dvd_sub (dvd_mul_of_dvd_left (by exact_mod_cast Nat.gcd_dvd_left r s) _)
        (dvd_mul_of_dvd_left (by exact_mod_cast Nat.gcd_dvd_right r s) _)
    rw [h] at hd
    have hd' : (↑(r.gcd s):ℤ) ∣ 1 := by cases flip <;> simpa using hd
    exact Nat.dvd_one.mp (by exact_mod_cast hd')
  have hs := seed_det flip r s hc
  have hm : (r:ℤ) ∣ seedA flip r s - (a:ℤ) := by
    have hd : (r:ℤ) ∣ (if flip then (-1:ℤ) else 1) * (seedA flip r s - (a:ℤ)) := by
      use seedA flip r s * b - (a:ℤ) * seedB flip r s
      linear_combination (a:ℤ)*hs - seedA flip r s*h
    cases flip <;> simpa only [Bool.false_eq_true, ite_false, ite_true, neg_one_mul, one_mul, Int.dvd_neg] using hd
  have hpr : 0 < (r:ℤ) := by exact_mod_cast hr
  have h₀ : 0 ≤ seedA flip r s := Int.emod_nonneg _ hpr.ne'
  have h₁ : seedA flip r s < (r:ℤ) := Int.emod_lt_of_pos _ hpr
  have he := Int.emod_add_mul_ediv (a:ℤ) r
  have hn := Int.emod_nonneg (a:ℤ) hpr.ne'
  have hl := Int.emod_lt_of_pos (a:ℤ) hpr
  have hz : seedA flip r s - (a:ℤ) % r = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d:=(r:ℤ))
    · rw [show seedA flip r s - (a:ℤ) % r =
        seedA flip r s - (a:ℤ) + (r:ℤ)*((a:ℤ)/r) by omega]
      exact Int.dvd_add hm (dvd_mul_right _ _)
    · omega
  have ha : seedA flip r s + (↑(a/r:ℕ):ℤ)*r = a := by
    rw [Int.natCast_ediv,mul_comm]
    omega
  refine ⟨ha, mul_left_cancel₀ hpr.ne' ?_⟩
  linear_combination hs - h + (s:ℤ)*ha

theorem row_coordinates (flip : Bool) (u y v x : ℕ)
    (hu : 0<u) (_hy : 0<y) (hv : 0<v) (_hx : 0<x) (hd : u*x=v*y+1) :
    let r := if flip then v else u
    let s := if flip then x else y
    let t := (if flip then u else v)/r
    if flip then r=v ∧ s=x ∧ seedA flip r s+(t:ℤ)*r=u ∧ seedB flip r s+(t:ℤ)*s=y
    else r=u ∧ s=y ∧ seedA flip r s+(t:ℤ)*r=v ∧ seedB flip r s+(t:ℤ)*s=x := by
  have h : (u:ℤ)*x = (v:ℤ)*y+1 := by exact_mod_cast hd
  cases flip
  · refine ⟨rfl,rfl,row_aux false u y v x hu ?_⟩
    rw [mul_comm (y:ℤ), ite_eq_right (by decide)]
    omega
  · refine ⟨rfl,rfl,row_aux true v x u y hv ?_⟩
    rw [mul_comm (x:ℤ), ite_eq_left rfl]
    omega

end MooreDensity.DetBox

