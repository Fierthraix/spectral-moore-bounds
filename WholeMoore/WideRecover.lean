module

public import WideScale
public import EucPoints

/-!
# Interpreting ordinary graph records in any of the parameter boxes
-/

@[expose] public section
namespace MooreDensity.DetBox.Wide
noncomputable section


open Finset
open scoped Classical

def read (l f : Bool) (z : ℕ × ℕ × ℕ) : ℕ :=
  let r := z.1
  let s := z.2.1
  let t := z.2.2
  let R := (seedA f r s + (t:ℤ)*r).toNat
  let S := (seedB f r s + (t:ℤ)*s).toNat
  if f then transpose l Euclid.degree R S r s else transpose l Euclid.degree r s R S

def pool (C : ℝ) (l f : Bool) (m U V W : ℕ) : Finset ℕ :=
  signs.biUnion fun z => (pts C m U V W (bad l f z.1 z.2)).image (read l f)

theorem pooled {C : ℝ} (hC : 0<C) (l f : Bool) (m U V W : ℕ)
    (hu : 2^m ≤ U) (hv : 2^m ≤ V) (hw : 2^m ≤ W) :
    ((pool C l f m U V W).card:ℝ) ≤ 4*(C*loss*(U:ℝ)*V*W/(1+(m:ℝ))^(201/100:ℝ)) := by
  let A := C*loss*(U:ℝ)*V*W/(1+(m:ℝ))^(201/100:ℝ)
  unfold pool
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _z ∈ signs, A := by
      apply sum_le_sum
      intro z hz
      simp only [signs,mem_product,mem_insert,mem_singleton] at hz
      exact (Nat.cast_le.mpr card_image_le).trans (pts_limit hC l f m U V W hu hv hw hz.1 hz.2)
    _ = _ := by rw [sum_const,nsmul_eq_mul,show signs.card = 4 by decide,Nat.cast_ofNat]

theorem record {C : ℝ} (hC : 0<C) (l f : Bool) (m U V W : ℕ) {k a b u y v x : ℕ}
    (h : transpose l (Grid k a b) u y v x) (ho : ordinary C k)
    (hu : 0 < u) (hy : 0 < y) (hv : 0 < v) (hx : 0 < x) (hd : u*x=v*y+1)
    (hr : (if f then v else u) < U)
    (hs : (if f then x else y) < V)
    (ht : (if f then u else v)/(if f then v else u) < W) :
    k ∈ pool C l f m U V W := by
  let r := if f then v else u
  let s := if f then x else y
  let t := (if f then u else v)/r
  have H := row_coordinates f u y v x hu hy hv hx hd
  have hz : transpose l Euclid.degree u y v x = k := by
    cases l <;> simp only [transpose,Bool.false_eq_true,↓reduceIte] at h ⊢ <;> exact h.degree.symm
  rw [pool,mem_biUnion]
  refine ⟨(signA k a b,signB b),?_,?_⟩
  · simp only [signs,mem_product,mem_insert,mem_singleton]
    exact ⟨signed _,signed _⟩
  rw [mem_image]
  refine ⟨(r,s,t),?_,?_⟩
  · rw [pts,mem_filter]
    refine ⟨mem_product.mpr ⟨mem_range.mpr hr,mem_product.mpr
      ⟨mem_range.mpr hs,mem_range.mpr ht⟩⟩,?_⟩
    have hp : smallP m ⊆ (2^m : ℕ).primesLE := by
      intro p hp
      obtain ⟨h₁,h₂,_⟩ := small_mem.mp hp
      exact Nat.mem_primesLE.mpr ⟨h₁.trans (Nat.pow_le_pow_right (by decide)
        (Nat.div_le_self m 2000)),h₂⟩
    apply le_trans (normal_cost ho _ hp)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply prod_le_prod₀
    · intro p _
      unfold hit
      split <;> norm_num
    · intro p hp
      have hp' := (small_mem.mp hp).2.1
      let : Fact p.Prime := ⟨hp'⟩
      apply sub_le_sub_left
      change badIndicator l f (signA k a b) (signB b) _ _ r s t p ≤ _
      rw [evaluate l f _ _ (seedA f) (seedB f) _ _ _ _ hp' u y v x hd H,w]
      split
      · cases l <;> simp only [transpose,Bool.false_eq_true,↓reduceIte] at h ⊢ <;>
          exact (hit_weight h p).le
      unfold hit
      split <;> norm_num
  · cases f <;> simp only [r,s,t,Bool.false_eq_true,↓reduceIte,read] at H ⊢ <;>
      obtain ⟨_,_,h₁,h₂⟩ := H <;> rw [h₁,h₂,Int.toNat_natCast,Int.toNat_natCast,hz]

end
end MooreDensity.DetBox.Wide

