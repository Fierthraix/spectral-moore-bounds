module

public import LogPoints
public import GapGrid

/-!
# Recovering the degree from a sifted row
-/

@[expose] public section
namespace MooreDensity.DetBox
noncomputable section


open Finset
open scoped Classical

def readDegree (f : Bool) (w : ℕ × ℕ × ℕ) : ℕ :=
  let r := w.1
  let s := w.2.1
  let t := w.2.2
  let R := (seedA f r s + (t:ℤ)*r).toNat
  let S := (seedB f r s + (t:ℤ)*s).toNat
  if f then s*(R+S) else S*(r+s)

def signs : Finset (ℤ × ℤ) := ({1,-1} : Finset ℤ) ×ˢ ({1,-1} : Finset ℤ)

def targets (f : Bool) (i j l : ℕ) : Finset ℕ :=
  signs.biUnion fun z => (points f i j l z.1 z.2).image (readDegree f)

theorem targets_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Bool) (i j l : ℕ), i ≤ j →
    ((targets f i j l).card : ℝ) ≤ C*(2:ℝ)^(i+j+l)/(1+((min i (j-i):ℕ):ℝ))^(3/2:ℝ) := by
  obtain ⟨C,hC,h⟩ := points_bound
  refine ⟨4*C,by positivity,?_⟩
  intro f i j l hij
  let V := C*(2:ℝ)^(i+j+l)/(1+((short i j:ℕ):ℝ))^(3/2:ℝ)
  unfold targets
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _z ∈ signs, V := by
      apply sum_le_sum
      intro z hz
      simp only [signs,mem_product,mem_insert,mem_singleton] at hz
      exact (Nat.cast_le.mpr card_image_le).trans (h f i j l _ _ hij hz.1 hz.2)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,show signs.card = 4 by decide]
      unfold V short
      push_cast
      ring

theorem records_target (f : Bool) (i j l : ℕ) {k a b u y v x : ℕ} (h : Grid k a b u y v x)
    (hr : (if f then v else u) < baseLength i)
    (hs : (if f then x else y) < sideLength i l)
    (ht : (if f then u else v)/(if f then v else u) < rowLength i j) :
    k ∈ targets f i j l := by
  let r := if f then v else u
  let s := if f then x else y
  let t := (if f then u else v)/r
  obtain ⟨hu,hy,hv,hx⟩ := h.pos
  have H := row_coordinates f u y v x hu hy hv hx h.det
  rw [targets,mem_biUnion]
  refine ⟨(signA k a b,signB b),?_,?_⟩
  · simp only [signs,mem_product,mem_insert,mem_singleton]
    exact ⟨signed _,signed _⟩
  rw [mem_image]
  refine ⟨(r,s,t),?_,?_⟩
  · rw [points,mem_filter]
    refine ⟨mem_product.mpr ⟨mem_range.mpr hr,mem_product.mpr
      ⟨mem_range.mpr hs,mem_range.mpr ht⟩⟩,?_⟩
    intro p hp
    have hp' := (small_mem.mp hp).2.1
    let : Fact p.Prime := ⟨hp'⟩
    exact bad_zero f _ _ _ _ r s t p hp' u y v x h.det H
      (h.first p) (h.second p) (h.third p)
  · cases f <;> simp only [r,s,t,Bool.false_eq_true,↓reduceIte,readDegree] at H ⊢ <;>
      obtain ⟨_,_,h₁,h₂⟩ := H
    · rw [h₂,Int.toNat_natCast,h.degree]
    · rw [h₁,h₂,Int.toNat_natCast,Int.toNat_natCast,h.degree]

end
end MooreDensity.DetBox

