module

public import ShiftModel

/-!
# Uniform shifted rectangular sieve

The first coordinate in the cube has length 2^N and carries no
weight. Cancel it to obtain the desired estimate on the two remaining
coordinates. Both orientations use the same absolute constant.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox.Wide
open Finset

theorem shift_sieve : ∃ C : ℝ, 0 < C ∧
    ∀ (f : Bool) (e n : ℤ) (m a b N U V : ℕ), 0 < m → 2^N ≤ U → 2^N ≤ V →
      (e=1 ∨ e= -1) → (n=1 ∨ n= -1) →
      (∑ i ∈ range U, ∑ j ∈ range V,
        Soft.survive (smallP N) (clippedShift f e n m a b i j)) ≤
        C*(U:ℝ)*V*Soft.sliceFactor m/(1+(N:ℝ))^(sliceExponent f) := by
  obtain ⟨C,hC,hnum⟩ := Soft.slice_numerics
  refine ⟨C,hC,?_⟩
  intro f e n m a b N U V hm hU hV he hn
  have ht := clipped_triple f m a b N he hn
  have hp : 0 < (2:ℕ)^N := by positivity
  have hd : 1 ≤ level N := Nat.one_le_pow _ _ (by decide)
  have hbox := ht.bound_sift hd hp le_rfl hU hV
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hbox
  have hr := sliceExponent_range f
  have hh := hnum N m (sliceRate f e n m) (sliceExponent f) hm hr.1
    (hr.2.trans (by norm_num)) (sliceShape f m he hn)
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^N by positivity)
  exact hbox.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring))

theorem shift_sieve_both : ∃ C : ℝ, 0 < C ∧
    ∀ (e n : ℤ) (m a b N U V : ℕ), 0 < m → 2^N ≤ U → 2^N ≤ V →
      (e=1 ∨ e= -1) → (n=1 ∨ n= -1) →
      (∑ i ∈ range U, ∑ j ∈ range V,
        Soft.survive (smallP N) (clippedX e n m a b i j)) ≤
        C*(U:ℝ)*V*(∏ p ∈ m.primeFactors, (1+20/(p:ℝ)))/(1+(N:ℝ))^(2:ℝ) ∧
      (∑ i ∈ range U, ∑ j ∈ range V,
        Soft.survive (smallP N) (clippedY e n m a b i j)) ≤
        C*(U:ℝ)*V*(∏ p ∈ m.primeFactors, (1+20/(p:ℝ)))/(1+(N:ℝ))^(9/4:ℝ) := by
  obtain ⟨C,hC,h⟩ := shift_sieve
  exact ⟨C,hC,fun e n m a b N U V hm hU hV he hn =>
    ⟨h false e n m a b N U V hm hU hV he hn,
      h true e n m a b N U V hm hU hV he hn⟩⟩

variable {k a b u y v x : ℕ}

/-- Exact retained contribution of a graph record with x fixed. -/
theorem clippedX_hit (G : Grid k a b u y v x) (v₀ y₀ i j p : ℕ)
    (hv : v = v₀+x^2*i) (hy : y = y₀+x^2*j) :
    clippedX (signA k a b) (signB b) x v₀ y₀ i j p =
      if p.Prime ∧ 11 ≤ p ∧ ¬p ∣ x then hit k p else 0 := by
  unfold clippedX clippedShift
  split
  · rename_i hp
    let : Fact p.Prime := ⟨hp.1⟩
    have hx : reduce p (x:R p) ≠ 0 := by
      rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
      exact hp.2.2
    have he : (u:R p)*x = (v:R p)*y+1 := by
      rw [← Nat.cast_mul,G.det,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    have hu : ((v:R p)*y+1)*(x:R p)⁻¹ = u := by
      rw [←he,mul_assoc,ZMod.mul_inv_of_unit _ (wideUnit p hx),mul_one]
    simp only [Bool.false_eq_true,ite_false,shiftedX,sliceX,← hv,← hy,hu,hit_weight G p]
  · rfl

/-- Exact retained contribution of a graph record with y fixed. -/
theorem clippedY_hit (G : Grid k a b u y v x) (u₀ x₀ i j p : ℕ)
    (hu : u = u₀+y^2*i) (hx : x = x₀+y^2*j) :
    clippedY (signA k a b) (signB b) y u₀ x₀ i j p =
      if p.Prime ∧ 11 ≤ p ∧ ¬p ∣ y then hit k p else 0 := by
  unfold clippedY clippedShift
  split
  · rename_i hp
    let : Fact p.Prime := ⟨hp.1⟩
    have hy : reduce p (y:R p) ≠ 0 := by
      rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
      exact hp.2.2
    have he : (u:R p)*x = (v:R p)*y+1 := by
      rw [← Nat.cast_mul,G.det,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    have hv : ((u:R p)*x-1)*(y:R p)⁻¹ = v := by
      rw [he,add_sub_cancel_right,mul_assoc,ZMod.mul_inv_of_unit _ (wideUnit p hy),mul_one]
    simp only [ite_true,shiftedY,sliceY,←hu,←hx,hv,hit_weight G p]
  · rfl

end MooreDensity.DetBox.Wide
end

