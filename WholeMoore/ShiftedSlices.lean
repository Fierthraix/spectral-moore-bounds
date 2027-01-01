module

public import WideSlices
public import DetParam

/-!
# Conditional shifts by the square of a fixed coordinate

After fixing both prefilter residues, the two free matrix entries
lie in progressions with step m². At each remaining prime the affine
maps on the two coordinates are independent permutations modulo p².
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox
open Finset

def shiftedX (e n : ℤ) (m v₀ y₀ i j p : ℕ) : ℝ :=
  sliceX e n p m (↑(v₀+m^2*i:ℕ)) (↑(y₀+m^2*j:ℕ))

def shiftedY (e n : ℤ) (m u₀ x₀ i j p : ℕ) : ℝ :=
  sliceY e n p m (↑(u₀+m^2*i:ℕ)) (↑(x₀+m^2*j:ℕ))

theorem shiftedX_period (e n : ℤ) (m v₀ y₀ p i j i' j' : ℕ)
    (hi : i ≡ i' [MOD p^2]) (hj : j ≡ j' [MOD p^2]) :
    shiftedX e n m v₀ y₀ i j p = shiftedX e n m v₀ y₀ i' j' p := by
  unfold shiftedX
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr ((hi.mul_left (m^2)).add_left v₀),
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((hj.mul_left (m^2)).add_left y₀)]

theorem shiftedY_period (e n : ℤ) (m u₀ x₀ p i j i' j' : ℕ)
    (hi : i ≡ i' [MOD p^2]) (hj : j ≡ j' [MOD p^2]) :
    shiftedY e n m u₀ x₀ i j p = shiftedY e n m u₀ x₀ i' j' p := by
  unfold shiftedY
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr ((hi.mul_left (m^2)).add_left u₀),
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((hj.mul_left (m^2)).add_left x₀)]

theorem shiftedX_range (e n : ℤ) (m v₀ y₀ i j p : ℕ) :
    0 ≤ shiftedX e n m v₀ y₀ i j p ∧ shiftedX e n m v₀ y₀ i j p ≤ 1 :=
  wideWeight_range e n p _ _ _ _

theorem shiftedY_range (e n : ℤ) (m u₀ x₀ i j p : ℕ) :
    0 ≤ shiftedY e n m u₀ x₀ i j p ∧ shiftedY e n m u₀ x₀ i j p ≤ 1 :=
  wideWeight_range e n p _ _ _ _

theorem shift_square_sum (m a p : ℕ) [Fact p.Prime] (hm : ¬p ∣ m) (F : R p → ℝ) :
    (∑ i ∈ range (p^2), F (↑(a+m^2*i:ℕ))) = ∑ z, F z := by
  have h : reduce p (m:R p) ≠ 0 := by rwa [map_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
  have hu := (wideUnit p h).pow 2
  let E := hu.unit.mulLeft.trans (Equiv.addLeft (a:R p))
  have he (i : ℕ) : (↑(a+m^2*i:ℕ):R p) = E i := by
    push_cast
    rfl
  simp only [he]
  exact (range_sum p (fun z => F (E z))).trans (Equiv.sum_comp E F)

theorem shift_square_sum_two (m a b p : ℕ) [Fact p.Prime] (hm : ¬p ∣ m)
    (F : R p → R p → ℝ) :
    (∑ i ∈ range (p^2), ∑ j ∈ range (p^2), F (↑(a+m^2*i:ℕ)) (↑(b+m^2*j:ℕ))) =
      ∑ z, ∑ w, F z w := by
  simp only [shift_square_sum m b p hm]
  exact shift_square_sum m a p hm (fun z => ∑ w, F z w)

theorem shiftedX_mean (e n : ℤ) (m v₀ y₀ p : ℕ) [Fact p.Prime] (hm : ¬p ∣ m) :
    (∑ i ∈ range (p^2), ∑ j ∈ range (p^2), shiftedX e n m v₀ y₀ i j p) =
      (p:ℝ)^4 * densityX e n p m := by
  have h : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold shiftedX densityX
  rw [shift_square_sum_two m v₀ y₀ p hm (sliceX e n p m),mul_div_cancel₀ _ (pow_ne_zero 4 h)]

theorem shiftedY_mean (e n : ℤ) (m u₀ x₀ p : ℕ) [Fact p.Prime] (hm : ¬p ∣ m) :
    (∑ i ∈ range (p^2), ∑ j ∈ range (p^2), shiftedY e n m u₀ x₀ i j p) =
      (p:ℝ)^4 * densityY e n p m := by
  have h : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold shiftedY densityY
  rw [shift_square_sum_two m u₀ x₀ p hm (sliceY e n p m),mul_div_cancel₀ _ (pow_ne_zero 4 h)]

end MooreDensity.DetBox
end

