module

public import FixedDensity
import all FixedDensity
import all FixedLocal

/-!
# Bounded class factors in the density problem

The two forms are k and k−xy=xu. Testing at exact prime divisors
outside the factors of x therefore detects the two signed squares
of the fixed pair (x,y).
-/

@[expose] public section
namespace MooreDensity.DetBox

open Finset Filter

theorem DensityZero.shift {P : ℕ → Prop} (hp : DensityZero P) (a : ℕ) :
    DensityZero fun k => a < k ∧ P (k-a) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
    (fun _ => by positivity) ?_
  intro X
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun k => k-a)
  · intro k hk
    obtain ⟨hi,ha,ht⟩ := mem_natSelected.mp hk
    exact mem_natSelected.mpr ⟨mem_Icc.mpr
      ⟨Nat.sub_pos_of_lt ha,(Nat.sub_le _ _).trans (mem_Icc.mp hi).2⟩,ht⟩
  · intro i hi j hj h
    have hi' := (mem_natSelected.mp hi).2.1
    have hj' := (mem_natSelected.mp hj).2.1
    change i-a=j-a at h
    omega

theorem xy_zero (x y : ℕ) :
    DensityZero fun k => ∃ a b u v, Grid k a b u y v x ∧
      ¬(IsSquare a ∧ (k%4=0 ∨ k%4=1)) := by
  apply (((sign_zero x (x*y)).shift (x*y)).or (sign_zero x (x*y))).mono
  rintro k ⟨a,b,u,v,h,hn⟩
  have hx := h.pos.2.2.2
  by_cases hB : IsSquare (-signB b * (x:ℤ) * y)
  · right
    have ha := signed ((k*(k-1)+a+b)/2)
    change signA k a b = 1 ∨ signA k a b = -1 at ha
    apply suspect_signed (e := -signA k a b) (by omega) (fun hh => hn (h.fixed_xy hB hh))
    intro p _ hl hd hh
    obtain ⟨hp,hp'⟩ := first_of_product h.degree hx hl hd hh
    rw [Int.cast_neg]
    exact h.third p hp hp'
  · left
    have hu := h.pos.1
    have he : k = x*u+x*y := by rw [h.degree,mul_add]
    refine ⟨by have := Nat.mul_pos hx hu; omega,?_⟩
    have hb : signB b = 1 ∨ signB b = -1 := signed _
    apply suspect_signed (by omega) hB
    intro p _ hl hd hh
    have ht : k-x*y=x*u := by omega
    obtain ⟨hp,hp'⟩ := first_of_product ht hx hl hd hh
    rw [Int.cast_neg]
    exact h.first p hp hp'

theorem fixed_xy_zero (M : ℕ) :
    DensityZero fun k => ∃ a b u y v x, Grid k a b u y v x ∧ x ≤ M ∧ y ≤ M ∧
      ¬(IsSquare a ∧ (k%4=0 ∨ k%4=1)) := by
  apply (zero_exists_le (fun x => zero_exists_le (xy_zero x) M) M).mono
  rintro k ⟨a,b,u,y,v,x,h,hx,hy,hn⟩
  exact ⟨x,hx,y,hy,a,b,u,v,h,hn⟩

end MooreDensity.DetBox
