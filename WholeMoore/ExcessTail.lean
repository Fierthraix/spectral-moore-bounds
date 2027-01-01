module

public import FixedXY
import all FixedPairs

/-!
# Large square divisors of consecutive integers

A square dividing k(k−1) splits into squares dividing the two coprime
factors. If the product exceeds M⁴ then at least one root exceeds M.
Counting each possible root separately gives a uniform 2X/M bound.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox

open Finset Filter
open scoped Classical Topology

theorem split_large_square {k a M : ℕ} (hk : 2 ≤ k) (ha : M^4 < a)
    (hs : IsSquare a) (hd : a ∣ k*(k-1)) :
    ∃ r : ℕ, M < r ∧ (r^2 ∣ k ∨ r^2 ∣ k-1) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hd
  have hc := Nat.Coprime.of_dvd hu hv
    ((Nat.coprime_self_sub_right (by omega : 1 ≤ k) |>.mpr) (Nat.coprime_one_right k))
  obtain ⟨r,hr⟩ := square_factor hc hs
  obtain ⟨s,ht⟩ := square_factor hc.symm (by rw [mul_comm]; exact hs)
  rw [← sq] at hr ht
  rw [hr] at hu ha
  rw [ht] at hv ha
  by_cases h : M < r
  · exact ⟨r,h,Or.inl hu⟩
  refine ⟨s,?_,Or.inr hv⟩
  by_contra! h'
  have hh := Nat.mul_le_mul (Nat.pow_le_pow_left (le_of_not_gt h) 2)
    (Nat.pow_le_pow_left h' 2)
  rw [← pow_add] at hh
  exact ha.not_ge hh

theorem inverse_tail (M X : ℕ) (hM : 1 ≤ M) :
    (∑ r ∈ Ioc M X, 1/(r:ℝ)^2) ≤ 1/(M:ℝ) := by
  by_cases h : M ≤ X
  · have he : Ioc M X = Ico (M+1) (X+1) := by
      ext i
      rw [mem_Ioc,mem_Ico]; omega
    let f (r : ℕ) := -(1:ℝ) / ((r-1:ℕ):ℝ)
    rw [he]
    calc
      _ ≤ ∑ r ∈ Ico (M+1) (X+1), (f (r+1)-f r) := by
        apply sum_le_sum
        intro r hr
        have hr' : 0 < r-1 := by have := (mem_Ico.mp hr).1; omega
        have hr'' : (r:ℝ) = ((r-1:ℕ):ℝ)+1 := by
          exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ r by omega)).symm
        unfold f
        rw [Nat.add_sub_cancel,hr'']
        field_simp
        linarith
      _ = f (X+1)-f (M+1) := sum_Ico_sub f (by omega)
      _ ≤ _ := by
        unfold f
        rw [Nat.add_sub_cancel,Nat.add_sub_cancel,neg_div,neg_div,sub_neg_eq_add]
        exact add_le_of_nonpos_left (by simp only [neg_nonpos]; positivity)
  · rw [Ioc_eq_empty_of_le (le_of_not_ge h),sum_empty]
    positivity

def squareExcess (X M : ℕ) :=
  (Icc 17 X).filter fun k => ∃ a : ℕ, M^4 < a ∧ IsSquare a ∧ a ∣ k*(k-1)

private def rootsAbove (X M : ℕ) :=
  (Ioc M X).biUnion fun r => (range X.succ).filter fun k => k ≠ 0 ∧ r^2 ∣ k

private theorem roots_above_count (X M : ℕ) (hM : 1 ≤ M) :
    ((rootsAbove X M).card:ℝ) ≤ X / (M:ℝ) := by
  calc
    _ ≤ ∑ r ∈ Ioc M X, ((X/r^2:ℕ):ℝ) := by
      rw [← Nat.cast_sum]
      apply Nat.cast_le.mpr
      simp_rw [← Nat.card_multiples']
      exact card_biUnion_le
    _ ≤ ∑ r ∈ Ioc M X, (X:ℝ) * (1/(r:ℝ)^2) := by
      apply sum_le_sum
      intro r _
      rw [← mul_div_assoc,mul_one,← Nat.cast_pow]
      exact Nat.cast_div_le
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (inverse_tail M X hM) (Nat.cast_nonneg _)).trans_eq
        (by ring)

private theorem roots_above_mem {X M r k : ℕ} (hp : 0 < k) (hx : k ≤ X)
    (hr : M < r) (hd : r^2 ∣ k) : k ∈ rootsAbove X M := by
  have hle := Nat.le_of_dvd hp (dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hd)
  exact mem_biUnion.mpr ⟨r,mem_Ioc.mpr ⟨hr,hle.trans hx⟩,
    mem_filter.mpr ⟨mem_range.mpr (by omega),hp.ne',hd⟩⟩

theorem square_excess_bound (X M : ℕ) (hM : 1 ≤ M) :
    ((squareExcess X M).card:ℝ) ≤ 2*(X:ℝ)/M := by
  have hs : squareExcess X M ⊆ rootsAbove X M ∪ (rootsAbove X M).image Nat.succ := by
    intro k hk
    obtain ⟨hi,a,ha,hs,hd⟩ := mem_filter.mp hk
    obtain ⟨hp,hx⟩ := mem_Icc.mp hi
    obtain ⟨r,hr,hd'|hd'⟩ := split_large_square (by omega) ha hs hd
    · exact mem_union_left _ (roots_above_mem (by omega) hx hr hd')
    · apply mem_union_right
      exact mem_image.mpr ⟨k-1,roots_above_mem (by omega) (by omega) hr hd',by omega⟩
  have hc := ((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_image_le _)
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_add, two_mul,add_div]
  exact add_le_add (roots_above_count X M hM) (roots_above_count X M hM)

/-- The excess cutoff is evaluated at each degree. It may oscillate. -/
theorem square_excess_zero {T : ℕ → ℕ} (hT : Tendsto T atTop atTop) :
    DensityZero fun k => 17 ≤ k ∧ ∃ a : ℕ, T k < a ∧ IsSquare a ∧ a ∣ k*(k-1) := by
  let P (k : ℕ) := 17 ≤ k ∧ ∃ a : ℕ, T k < a ∧ IsSquare a ∧ a ∣ k*(k-1)
  change Tendsto (fun X : ℕ => ((natSelected P X).card:ℝ)/X) atTop (𝓝 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlim := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨M,hm,hM⟩ := ((hlim.eventually_lt_const hε).and (eventually_ge_atTop 1)).exists
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hT.eventually (eventually_ge_atTop (M^4)))
  have hsub (X : ℕ) : natSelected P X ⊆ range N ∪ squareExcess X M := by
    intro k hk
    obtain ⟨hi,hp,a,ha,hs,hd⟩ := mem_natSelected.mp hk
    rcases lt_or_ge k N with h|h
    · exact mem_union_left _ (mem_range.mpr h)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,(mem_Icc.mp hi).2⟩,a,
      (hN k h).trans_lt ha,hs,hd⟩)
  have hn := ((tendsto_const_nhds (x:=(N:ℝ))).div_atTop
    tendsto_natCast_atTop_atTop).add (tendsto_const_nhds (x:=2/(M:ℝ)))
  rw [zero_add] at hn
  filter_upwards [hn.eventually_lt_const hm,eventually_gt_atTop 0] with X he hX
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  have hc := (card_le_card (hsub X)).trans (card_union_le _ _)
  rw [card_range] at hc
  have hl : ((natSelected P X).card:ℝ) ≤ N + 2*(X:ℝ)/M := by
    apply le_trans _ (add_le_add_right (square_excess_bound X M hM) (N:ℝ))
    exact_mod_cast hc
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right hl (by positivity)) _
  rw [add_div,show 2*(X:ℝ)/M /X = 2/(M:ℝ) by field_simp]
  exact he

end MooreDensity.DetBox
end
