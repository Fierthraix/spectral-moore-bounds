module

public import EucSparse
public import EucPotential

/-!
# The Euclidean step in a positive slope interval
-/

@[expose] public section
namespace MooreDensity.DetBox.Euclid
noncomputable section


open Finset
open scoped Classical

structure Entry (Y : ℕ) (l : Path) (f : Bool) (e n : ℤ) (k r s a b : ℕ) : Prop where
  pos : 0 < r
  ord : r ≤ a
  s₁ : r=1 ∨ 0<s
  s₂ : s ≤ Y*r
  b₁ : a=1 ∨ 0<b
  b₂ : b ≤ Y*a
  det : if f then a*s = r*b+1 else r*b = a*s+1
  obs : if f then pull (works e n k) l a b r s else pull (works e n k) l r s a b

variable {Y : ℕ} {l : Path} {f : Bool} {e n : ℤ} {k r s a b : ℕ}

theorem Entry.remainder (h : Entry Y l f e n k r s a b) (hr : 2 ≤ r) :
    0 < a%r := by
  by_contra! hz
  obtain ⟨m,hm⟩ := Nat.dvd_of_mod_eq_zero (show a%r = 0 by omega)
  have hd := h.det
  rw [hm,mul_assoc] at hd
  have hw : r ∣ 1 := by
    split at hd
    · exact (Nat.dvd_add_right (dvd_mul_right r b)).mp
        (hd ▸ dvd_mul_right r (m*s) : r ∣ r*b+1)
    · exact (Nat.dvd_add_right (dvd_mul_right r (m*s))).mp
        (hd ▸ dvd_mul_right r b : r ∣ r*(m*s)+1)
  have := Nat.eq_one_of_dvd_one hw
  omega

theorem Entry.next (h : Entry Y l f e n k r s a b) (hr : 2 ≤ r) :
    Entry Y ((f,a/r)::l) (!f) e n k (a%r) (b-a/r*s) r s := by
  have hm := h.remainder hr
  let t := a/r
  let z := a%r
  have he : a = z+t*r := by unfold z t; rw [mul_comm]; exact (Nat.mod_add_div _ _).symm
  have hd := h.det
  rw [he,add_mul,mul_assoc,← mul_assoc t r s,mul_comm t r,mul_assoc] at hd
  have hs := h.s₁
  have hs' : 0<s := by omega
  have hz : 0<z := hm
  have hh := Nat.le_mul_of_pos_right z hs'
  have hb : t*s ≤ b := by
    apply le_of_not_gt
    intro hlt
    have hl := Nat.mul_le_mul_left r hlt
    rw [Nat.mul_succ] at hl
    split at hd <;> omega
  have hpos : z=1 ∨ 0<b-t*s := by
    by_cases ht : b=t*s
    · rw [ht] at hd
      split at hd <;> omega
    omega
  have hb' : b ≤ t*s+Y*z := by
    apply le_of_not_gt
    intro hlt
    have hl := Nat.mul_le_mul_left r hlt
    rw [Nat.mul_succ,mul_add] at hl
    have hh := Nat.mul_le_mul_left z h.s₂
    rw [←mul_assoc,mul_comm z Y,mul_comm _ r] at hh
    split at hd <;> omega
  have hb'' : b-t*s+t*s=b := Nat.sub_add_cancel (by omega)
  have hm' : z < r := Nat.mod_lt _ h.pos
  change Entry Y ((f,t)::l) (!f) e n k z (b-t*s) r s
  refine ⟨hm,hm'.le,hpos,by omega,hs,h.s₂,?_,?_⟩
  · have hl := Nat.mul_le_mul_left r (show t*s ≤ b by omega)
    cases f <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] at hd ⊢ <;>
      rw [Nat.mul_sub] <;> omega
  · have hw := h.obs
    cases f <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,pull_left,pull_right,Nat.cast_id] at hw ⊢ <;>
      rw [←he,hb''] <;> exact hw

end
end MooreDensity.DetBox.Euclid

