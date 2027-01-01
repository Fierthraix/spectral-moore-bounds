module

public import FixedPairs
import all Grid

/-!
# Exact-prime tests for a fixed row

For a fixed pair (x,v), the forms v k + x = x(x+v)u and k detect the
first and third tests. For a fixed pair (y,u), the form k detects both
middle tests. Each threshold depends only on the fixed pair.
-/

@[expose] public section
namespace MooreDensity.DetBox

variable {k a b u y v x : ℕ}

theorem Grid.middle (h : Grid k a b u y v x) (p : ℕ) [Fact p.Prime]
    (hp : p ∣ x) (hh : ¬p^2 ∣ x) : IsSquare ((signB b:ZMod p)*u*y) := by
  by_cases hu : p ∣ u
  · simp [(ZMod.natCast_eq_zero_iff u p).mpr hu]
  obtain ⟨t,ht,ht'⟩ := once hp hh hu
  have h₁ : (p:ℤ)*t=(k:ℤ)-a := by rw [ht,h.degree,h.classSize]; push_cast; ring
  have h₂ := Nat.odd_iff.mp h.oddB
  have hm := (h.tests.quotient_stack p t ((b+1)/2) (by omega) h₁ ht').2
  have hz := (ZMod.natCast_eq_zero_iff x p).mpr hp
  have hd : (v:ZMod p)*y = -1 := by
    have hd := congrArg (fun n : ℕ => (n:ZMod p)) h.det
    push_cast at hd
    rw [hz,mul_zero] at hd
    exact eq_neg_of_add_eq_zero_left hd.symm
  have hb : (b:ZMod p) = v * (u:ZMod p) := by
    rw [h.classes]; push_cast; rw [hz,zero_add,mul_add,hd]; ring
  have hs := hm.mul (show IsSquare ((y:ZMod p)^2) from ⟨y,sq _⟩)
  convert hs using 1
  rw [signB,Int.cast_pow,Int.cast_neg,Int.cast_one,hb]
  linear_combination ((-1:ZMod p)^((b+1)/2)) * u * y * hd

private theorem first_of_product {z t m p : ℕ} [Fact p.Prime]
    (hz : z = m*t) (hm : 0 < m) (hl : m < p) (hd : p ∣ z) (hh : ¬p^2 ∣ z) :
    p ∣ t ∧ ¬p^2 ∣ t := by
  rw [hz] at hd hh
  exact ⟨((Fact.out : p.Prime).dvd_mul.mp hd).resolve_left
    (fun h => hl.not_ge (Nat.le_of_dvd hm h)),fun h => hh (dvd_mul_of_dvd_right h _)⟩

theorem Grid.xv_B (h : Grid k a b u y v x) (p : ℕ) [Fact p.Prime]
    (hl : x*(x+v) < p) (hd : p ∣ v*k+x) (hh : ¬p^2 ∣ v*k+x) :
    IsSquare ((signB b:ZMod p)*x*v) := by
  have hx := h.pos.2.2.2
  have he : v*k+x = x*(x+v)*u := by
    rw [h.degree]
    nlinarith [congrArg (fun z => x*z) h.det]
  obtain ⟨hp,hp'⟩ := first_of_product he (by positivity) hl hd hh
  have hz := (ZMod.natCast_eq_zero_iff u p).mpr hp
  have hv : (v:ZMod p)*y = -1 := by
    have ht := congrArg (fun n : ℕ => (n:ZMod p)) h.det
    push_cast at ht
    rw [hz,zero_mul] at ht
    exact eq_neg_of_add_eq_zero_left ht.symm
  have hs := (h.first p hp hp').mul (show IsSquare ((v:ZMod p)^2) from ⟨v,sq _⟩)
  convert hs using 1
  linear_combination (signB b:ZMod p)*x*v*hv

theorem Grid.xv_A (h : Grid k a b u y v x) (p : ℕ) [Fact p.Prime]
    (hl : x < p) (hd : p ∣ k) (hh : ¬p^2 ∣ k) :
    IsSquare ((signA k a b:ZMod p)*x*(x+v:ℕ)) := by
  obtain ⟨hp,hp'⟩ := first_of_product h.degree h.pos.2.2.2 hl hd hh
  have he : k = (x+v)*y+1 := by rw [h.degree]; nlinarith [h.det]
  have hv : ((x+v:ℕ):ZMod p)*y = -1 := by
    have ht := congrArg (fun n : ℕ => (n:ZMod p)) he
    rw [(ZMod.natCast_eq_zero_iff k p).mpr hd, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at ht
    exact eq_neg_of_add_eq_zero_left ht.symm
  have hs := (h.third p hp hp').mul (show IsSquare (((x+v:ℕ):ZMod p)^2) from ⟨_,sq _⟩)
  convert hs using 1
  linear_combination (signA k a b:ZMod p)*x*(x+v:ℕ)*hv

theorem Grid.yu_AB (h : Grid k a b u y v x) (p : ℕ) [Fact p.Prime]
    (hl : u+y < p) (hd : p ∣ k) (hh : ¬p^2 ∣ k) :
    IsSquare ((signB b:ZMod p)*u*y) ∧ IsSquare ((signA k a b:ZMod p)*y*(u+y:ℕ)) := by
  have he : k = (u+y)*x := h.degree.trans (mul_comm _ _)
  obtain ⟨hp,hp'⟩ := first_of_product he (Nat.add_pos_left h.pos.1 _) hl hd hh
  rw [Nat.cast_add]
  exact ⟨h.middle p hp hp',h.second p hp hp'⟩

end MooreDensity.DetBox
