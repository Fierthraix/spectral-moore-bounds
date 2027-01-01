module

public import WideSlicesDefs

/-!
# A uniform bound for the degrees in a single pair of progressions

Each selected lattice point has weight at least one. The image under
decoding may identify degrees, so the same bound applies to the image.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox.Wide

open Finset
open scoped Classical

private theorem threshold_card (U V : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (F : ℕ → ℕ → ℝ) (hF : ∀ i j, 0 ≤ F i j) :
    (((range U ×ˢ range V).filter (fun z => 1 ≤ c*F z.1 z.2)).card : ℝ) ≤
      c*(∑ i ∈ range U, ∑ j ∈ range V, F i j) := by
  rw [← sum_product',mul_sum,← sum_boole]
  apply sum_le_sum
  intro z _
  split
  · assumption
  · exact mul_nonneg hc (hF _ _)

theorem sliver_bound : ∃ D : ℝ, 0 < D ∧
    ∀ (C : ℝ), 0 < C → ∀ (f : Bool) (e n : ℤ) (i j d m : ℕ) (z w : ℕ × ℕ),
      2*i+2 ≤ min j d → m ∈ Ico (2^i) (2^(i+1)) →
      (e=1 ∨ e= -1) → (n=1 ∨ n= -1) →
      ((sliver C f e n m j d z w).card:ℝ) ≤
        D*C*axis m d*axis m j*Soft.sliceFactor m*tilt f m*
          (1+((min j d:ℕ):ℝ))^(37/50:ℝ)/(1+((min j d / 2:ℕ):ℝ))^(7/4+digit f) := by
  obtain ⟨D,hD,h⟩ := shift_sieve
  refine ⟨D,hD,?_⟩
  intro C hC f e n i j d m z w hi hm he hn
  let A := offset m z.1 w.1
  let B := offset m z.2 w.2
  let c := C*(1+((min j d:ℕ):ℝ))^(37/50:ℝ)*tilt f m
  let F := fun r s => Soft.survive (smallP (min j d / 2)) (clippedShift f e n m A B r s)
  have hc : 0 ≤ c := by
    unfold c tilt
    split <;> positivity
  have hF (r s : ℕ) : 0 ≤ F r s :=
    prod_nonneg fun p _ => sub_nonneg.mpr (clipped_range f e n m A B r s p).2
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) (mem_Ico.mp hm).1
  obtain ⟨hj,hd,_⟩ := axis_size i j d m hi hm
  have hs := h f e n m A B (min j d / 2) (axis m d) (axis m j) hm0 hd hj he hn
  have hf : sliceExponent f = 7/4+digit f := by cases f <;> norm_num [sliceExponent,digit]
  rw [hf] at hs
  have hcard : (sliver C f e n m j d z w).card ≤ (atoms C f e n m j d A B).card :=
    card_image_le
  refine (Nat.cast_le.mpr hcard).trans ((threshold_card _ _ c hc F hF).trans ?_)
  exact (mul_le_mul_of_nonneg_left hs hc).trans_eq (by unfold c; ring)

end MooreDensity.DetBox.Wide
end
