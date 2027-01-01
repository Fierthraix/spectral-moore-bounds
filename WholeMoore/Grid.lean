module

public import DetDefs
public import Paired

/-!
# Three simultaneous congruence obstructions for a determinant-one array
-/

@[expose] public section
namespace MooreDensity.DetBox
noncomputable section


open SharpMoore.General

structure Grid (k a b u y v x : ℕ) : Prop where
  pos : 0 < u ∧ 0 < y ∧ 0 < v ∧ 0 < x
  det : u*x=v*y+1
  degree : k=x*(u+y)
  classSize : a=x*y
  classes : b=(x+v)*(u+y)+1
  oddA : Odd a
  oddB : Odd b
  tests : Tests k a b

variable {k a b u y v x : ℕ}

lemma Grid.area (h : Grid k a b u y v x) : k*(k-1)+a=a*b := by
  have hk : k-1=y*(x+v) := by
    rw [h.degree,mul_add,mul_comm x u,h.det]
    rw [show v*y+1+x*y=y*(x+v)+1 by ring, Nat.add_sub_cancel]
  rw [hk,h.degree,h.classSize,h.classes]
  ring

def signA (k a b : ℕ) : ℤ := (-1)^((k*(k-1)+a+b)/2)
def signB (b : ℕ) : ℤ := (-1)^((b+1)/2)

lemma signed (n : ℕ) : (-1:ℤ)^n = 1 ∨ (-1:ℤ)^n = -1 := by
  rcases Nat.even_or_odd n with h|h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow

private lemma once {p z a : ℕ} [Fact p.Prime] (hz : p ∣ z) (hh : ¬p^2 ∣ z)
    (ha : ¬p ∣ a) : ∃ t : ℤ, (p:ℤ)*t = ↑(z*a) ∧ (t:ZMod p) ≠ 0 := by
  obtain ⟨r,rfl⟩ := hz
  have hr : ¬p ∣ r := by rw [sq,Nat.mul_dvd_mul_iff_left (Fact.out : p.Prime).pos] at hh; exact hh
  refine ⟨↑(r*a:ℕ),by push_cast; ring,?_⟩
  rw [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
  exact fun e => ((Fact.out : p.Prime).dvd_mul.mp e).elim hr ha

lemma Grid.first (h : Grid k a b u y v x) (p : ℕ) [Fact p.Prime]
    (hp : p ∣ u) (hh : ¬p^2 ∣ u) :
    IsSquare (-(signB b:ZMod p)*x*y) := by
  by_cases hx : p ∣ x
  · simp [(ZMod.natCast_eq_zero_iff x p).mpr hx]
  obtain ⟨t,ht,ht'⟩ := once hp hh hx
  have h₁ : (p:ℤ)*t=(k:ℤ)-a := by rw [ht,h.degree,h.classSize]; push_cast; ring
  have h₂ := Nat.odd_iff.mp h.oddB
  have hm := (h.tests.quotient_stack p t ((b+1)/2) (by omega) h₁ ht').1
  rw [signB,Int.cast_pow,Int.cast_neg,Int.cast_one,mul_assoc,← Nat.cast_mul,← h.classSize,
    neg_mul,← mul_neg]
  exact hm

lemma Grid.parity (h : Grid k a b u y v x) :
    k*(k-1)+a+b=2*((k*(k-1)+a+b)/2) := by
  have ho := Nat.odd_iff.mp (h.oddA.mul h.oddB)
  have hb := Nat.odd_iff.mp h.oddB
  rw [h.area]
  omega

lemma Grid.second (h : Grid k a b u y v x) (p : ℕ) [Fact p.Prime]
    (hp : p ∣ x) (hh : ¬p^2 ∣ x) :
    IsSquare ((signA k a b:ZMod p)*y*((u:ZMod p)+y)) := by
  by_cases hu : p ∣ u+y
  · have hz := (ZMod.natCast_eq_zero_iff (u+y) p).mpr hu
    rw [Nat.cast_add] at hz
    simp [hz]
  obtain ⟨t,ht,ht'⟩ := once hp hh hu
  rw [← h.degree] at ht
  have hm := (h.tests.residue p t _ h.parity ht ht').1
  have hz := (ZMod.natCast_eq_zero_iff x p).mpr hp
  have hd : (v:ZMod p)*y = -1 := by
    have hd := congrArg (fun n : ℕ => (n:ZMod p)) h.det
    push_cast at hd
    rw [hz,mul_zero] at hd
    exact eq_neg_of_add_eq_zero_left hd.symm
  have ht := hm.mul (show IsSquare ((y:ZMod p)^2) by exact ⟨y,sq _⟩)
  convert ht using 1
  rw [signA,Int.cast_pow,Int.cast_neg,Int.cast_one,h.classes]
  push_cast
  rw [hz]
  linear_combination ((-1:ZMod p)^((k*(k-1)+a+((x+v)*(u+y)+1))/2)) *
    y * ((u:ZMod p)+y) * hd

lemma Grid.third (h : Grid k a b u y v x) (p : ℕ) [Fact p.Prime]
    (hp : p ∣ u+y) (hh : ¬p^2 ∣ u+y) :
    IsSquare (-(signA k a b:ZMod p)*x*y) := by
  by_cases hx : p ∣ x
  · simp [(ZMod.natCast_eq_zero_iff x p).mpr hx]
  by_cases hy : p ∣ y
  · simp [(ZMod.natCast_eq_zero_iff y p).mpr hy]
  obtain ⟨t,ht,ht'⟩ := once hp hh hx
  rw [mul_comm (u+y),← h.degree] at ht
  have ha : (a:ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff,h.classSize]
    exact fun e => ((Fact.out : p.Prime).dvd_mul.mp e).elim hx hy
  have hm := (h.tests.residue p t _ h.parity ht ht').2 ha
  obtain ⟨l,hl⟩ := h.oddB
  have he : (-(a:ZMod p))^b = -(a:ZMod p) * (-(a:ZMod p))^(2*l) := by
    rw [hl,pow_succ']
  rw [he,← mul_assoc] at hm
  rw [signA,Int.cast_pow,Int.cast_neg,Int.cast_one,mul_assoc,← Nat.cast_mul,← h.classSize,
    neg_mul,← mul_neg]
  exact IsSquare.of_mul_right (pow_ne_zero _ (neg_ne_zero.mpr ha)) hm
    ((even_two_mul l).isSquare_pow _)

end
end MooreDensity.DetBox

