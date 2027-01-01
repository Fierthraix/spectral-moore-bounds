module

public import WideBox
public import LogRecovery

/-!
# Three independent dyadic indices for a grid below the half threshold
-/

@[expose] public section
namespace MooreDensity.DetBox.Wide
noncomputable section


open Finset
open scoped Classical

def sm (f : Bool) (x y : ℕ) := if f then y else x
def bg (f : Bool) (x y : ℕ) := if f then x else y

structure Scale (f : Bool) (i j d u y v x : ℕ) : Prop where
  small : 2^i ≤ sm f x y
  small' : sm f x y < 2^(i+1)
  large : 2^(i+j) ≤ bg f x y
  large' : bg f x y < 2^(i+j+1)
  ratio : 2^d*y ≤ u
  ratio' : u < 2^(d+1)*y
  other : v < 2^(d+1)*x

def degrees (C : ℝ) (f : Bool) (i j d : ℕ) : Finset ℕ :=
  (range (2^(2*i+j+d+4))).filter fun k => ordinary C k ∧
    ∃ a b u y v x, Grid k a b u y v x ∧ Scale f i j d u y v x

variable {C : ℝ} {k a b u y v x i j d : ℕ} {f : Bool}

lemma Scale.limits (H : Scale f i j d u y v x) (G : Grid k a b u y v x) :
    2^(2*i+j+d) ≤ k ∧ k < 2^(2*i+j+d+4) := by
  have he : sm f x y * bg f x y = x*y := by cases f <;> simp [sm,bg,mul_comm]
  have hm : 2^i * 2^(i+j) ≤ x*y := he ▸ Nat.mul_le_mul H.small H.large
  have hm' : x*y < 2^(i+1) * 2^(i+j+1) := he ▸ Nat.mul_lt_mul_of_lt_of_lt H.small' H.large'
  obtain ⟨_,hy,_,hx⟩ := G.pos
  rw [G.degree]
  constructor
  · calc
      _ = 2^d * (2^i * 2^(i+j)) := by rw [←pow_add,←pow_add]; congr 1; omega
      _ ≤ 2^d*(x*y) := Nat.mul_le_mul_left _ hm
      _ = x*(2^d*y) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (H.ratio.trans (by omega))
  · have hl : y ≤ 2^(d+1)*y := Nat.le_mul_of_pos_left _ (by positivity)
    have hu : u+y < 2^(d+2)*y := by rw [pow_succ,mul_assoc]; nlinarith [H.ratio']
    calc
      _ < x*(2^(d+2)*y) := Nat.mul_lt_mul_of_pos_left hu hx
      _ = 2^(d+2)*(x*y) := by ring
      _ < 2^(d+2)*(2^(i+1) * 2^(i+j+1)) := Nat.mul_lt_mul_of_pos_left hm' (by positivity)
      _ = _ := by rw [←pow_add,←pow_add]; congr 1; omega

end
end MooreDensity.DetBox.Wide

