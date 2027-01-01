module

public import CleanSquares
public import CellDefs

/-!
# The analytic obstruction for an intermediate graph's compatible partitions
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open SharpMoore SharpMoore.General MooreGap SimpleGraph
open scoped Classical

variable {k a : ℕ}

/-- All intermediate orders for a restricted degree have odd square class size. -/
theorem intermediate_size (h : Restricted k) (ha : 1 < a) (hu : a < k-1)
    (hn : 2*(k*(k-1)+a) ∈ sortedOrders k (Real.sqrt k)) :
    Odd a ∧ IsSquare a ∧ a ∣ k := by
  have hk := h.1
  have h₁ : planeSize k < 2*(k*(k-1)+a) := by unfold planeSize; omega
  have h₂ : k*(k-1)+k = k^2 := by rw [← mul_add_one,Nat.sub_add_cancel (by omega),sq]
  rcases h.endpoint.2 _ hn h₁ with he|he|⟨b,_,_,ho,hs,hd,he⟩
  · omega
  · omega
  · have : a=b := by omega
    exact this.symm ▸ (show Odd b ∧ IsSquare b ∧ b ∣ k from ⟨ho,hs,hd⟩)

theorem odd_block_count (he : Even k) (ho : Odd a) (hd : a ∣ k) :
    Odd (k*(k-1)/a+1) := by
  have h := he.mul_right (k-1)
  rw [← Nat.div_mul_cancel (dvd_mul_of_dvd_left hd (k-1))] at h
  have hh := (Nat.even_mul.mp h).resolve_right (Nat.not_even_iff_odd.mpr ho)
  rw [Nat.odd_iff]
  have := Nat.even_iff.mp hh
  omega

theorem square_factor {c r : ℕ} (ha : IsSquare a) (he : a=c*r)
    (hc : IsSquare c) (h₁ : 0 < c) : IsSquare r := by
  apply Rat.isSquare_natCast_iff.mp
  have h₂ := Rat.isSquare_natCast_iff.mpr ha
  have h₃ := Rat.isSquare_natCast_iff.mpr hc
  have he' : (r:ℚ) = a/c := by
    rw [he,Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity)]
  rw [he']
  exact h₂.div h₃

theorem cell_arithmetic {c r : ℕ} (h : Restricted k) (hc : cleanSquares k)
    (ha : 1 < a) (hu : a < k-1) (hn : 2*(k*(k-1)+a) ∈ sortedOrders k (Real.sqrt k))
    (he : a=c*r) (hr : partitionResidues a c k) : IsSquare c ∧ IsSquare r := by
  obtain ⟨ho,hs,hd⟩ := intermediate_size h ha hu hn
  have hj : c ∣ a := ⟨r,he⟩
  have hle := Nat.le_of_dvd (by omega : 0 < a) hj
  have hs' := hc a (by omega) hs hd c hle (ho.of_dvd_nat hj) hr
  exact ⟨hs',square_factor hs he hs' (Nat.pos_of_dvd_of_pos hj (by omega))⟩

end
end MooreDensity

