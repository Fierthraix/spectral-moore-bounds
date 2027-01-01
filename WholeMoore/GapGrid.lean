module

public import Grid

/-!
# From a positive order deficit to a determinant-one grid

Write h = k-a. Splitting m across the consecutive integers h and h-1
gives h = ux and h-1 = vy. The common scale w controls the second
coordinate of either row without choosing an orientation.
-/

@[expose] public section
namespace MooreDensity.DetBox
open SharpMoore.General

theorem gap_grid (k a m X T : ℕ) (hk : k ≤ X) (ha : 1 < a)
    (ha' : a < k-1) (hm : 2 ≤ m) (he : (k-a)*(k-a-1) = a*m)
    (ht : (T+2)*(k-a) ≤ k) (hoa : Odd a) (hob : Odd (k*(k-1)/a+1))
    (hs : Tests k a (k*(k-1)/a+1)) :
    ∃ u y v x w : ℕ, Grid k a (k*(k-1)/a+1) u y v x ∧ T < w ∧
      u*v*w^2 ≤ X ∧ y < (w+1)*u ∧ x ≤ (w+1)*v := by
  let h := k-a
  have hh : 2 ≤ h := by unfold h; omega
  have ha₀ : 0 < a := by omega
  have hp : 0 < m := by omega
  have hka : k = a+h := by unfold h; omega
  change h*(h-1)=a*m at he
  change (T+2)*h ≤ k at ht
  let w := (h-1)/m
  have hw : T < w := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    apply le_of_mul_le_mul_left _ (show 0 < h by omega)
    calc
      h*((T+1)*m) = (T+1)*h*m := by ring
      _ ≤ a*m := Nat.mul_le_mul_right m (by nlinarith : (T+1)*h ≤ a)
      _ = h*(h-1) := he.symm
  have hw₁ : w*m ≤ h-1 := Nat.div_mul_le_self _ _
  have hw₂ : h-1 < (w+1)*m := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self w)
  have hX : m*w^2 ≤ X := by
    apply le_trans _ (show a ≤ X by omega)
    apply le_of_mul_le_mul_right _ hp
    rw [← he,show m*w^2*m = w*m*(w*m) by ring]
    exact Nat.mul_le_mul (by omega) hw₁
  obtain ⟨u,v,h₁,h₂,h₃⟩ := Nat.dvd_mul.mp (show m ∣ h*(h-1) by rw [he]; exact dvd_mul_left _ _)
  have hu : 0 < u := Nat.pos_of_dvd_of_pos h₁ (by omega)
  have hv : 0 < v := Nat.pos_of_dvd_of_pos h₂ (by omega)
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  have hx₀ : 0 < x := Nat.pos_of_mul_pos_left (by rw [← hx]; omega : 0 < u*x)
  have hy₀ : 0 < y := Nat.pos_of_mul_pos_left (by rw [← hy]; omega : 0 < v*y)
  have hdet : u*x=v*y+1 := by omega
  have hclass : a=x*y := by
    apply mul_right_cancel₀ hp.ne'
    rw [← he,← h₃,hy,hx]
    ring
  have hdeg : k=x*(u+y) := by rw [hka,hclass,hx]; ring
  have hprev : k-1=y*(x+v) := by
    rw [show k-1=a+(h-1) by omega, hclass,hy]
    ring
  have hb : k*(k-1)/a+1=(x+v)*(u+y)+1 := by
    rw [show k*(k-1)=a*((x+v)*(u+y)) by rw [hprev,hdeg,hclass]; ring,
      Nat.mul_div_cancel_left _ ha₀]
  refine ⟨u,y,v,x,w,⟨⟨hu,hy₀,hv,hx₀⟩,hdet,hdeg,hclass,hb,hoa,hob,hs⟩,hw,?_,?_,?_⟩
  · rwa [h₃]
  · apply lt_of_mul_lt_mul_left _ hv.le
    rw [← hy,show v*((w+1)*u)=(w+1)*(u*v) by ring,h₃]
    exact hw₂
  · apply le_of_mul_le_mul_left _ hu
    rw [← hx,show u*((w+1)*v)=(w+1)*(u*v) by ring,h₃]
    omega

end MooreDensity.DetBox

