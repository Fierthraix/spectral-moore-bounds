module

public import ExactSquare
public import SquareFinite

@[expose] public section
noncomputable section
namespace MooreDensity
open Finset Filter Asymptotics Real
open scoped Classical Topology

private theorem exact_subset (d Y X : ℕ) : exactSquareSet d X ⊆ squareRootSet d Y X := by
  intro q h
  obtain ⟨h,h4,hdiv,hf⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨h,h4,hdiv,fun p hp => ?_⟩
  obtain ⟨hp,ht⟩ := mem_filter.mp hp
  exact hf p (Nat.mem_primesLE.mp hp).2 ht

private theorem exact_cover (d Y X : ℕ) :
    squareRootSet d Y X ⊆ exactSquareSet d X ∪ squareTail X Y := by
  intro q h
  obtain ⟨h,h4,hdiv,hf⟩ := mem_filter.mp h
  rw [mem_union]
  by_cases ho : ∀ p : ℕ, p.Prime → 2 < p → ¬ (d*p)^2 ∣ q+1
  · exact Or.inl (mem_filter.mpr ⟨h,h4,hdiv,ho⟩)
  push Not at ho
  obtain ⟨p,hp,h2,hd⟩ := ho
  refine Or.inr (mem_filter.mpr ⟨h,p,?_,?_⟩)
  · by_contra! hh
    exact hf p (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hh,hp⟩,h2⟩) hd
  · rw [mul_pow] at hd
    exact dvd_of_mul_left_dvd hd

private theorem exact_square_scaled_le (d : ℕ) {X : ℕ} (hx : 1<X) (Y : ℕ) :
    ((exactSquareSet d X).card:ℝ)*log X/X ≤ ((squareRootSet d Y X).card:ℝ)*log X/X := by
  have := log_pos (show (1:ℝ)<X by exact_mod_cast hx)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (exact_subset d Y X))) this.le) (by positivity)

private theorem exact_square_scaled_ge (d : ℕ) {X : ℕ} (hx : 1<X) (Y : ℕ) :
    ((squareRootSet d Y X).card:ℝ)*log X/X -
      (576/((Y:ℝ)+1) + 56/(eighthRoot X:ℝ)) ≤ ((exactSquareSet d X).card:ℝ)*log X/X := by
  have hl := log_pos (show (1:ℝ)<X by exact_mod_cast hx)
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card (exact_cover d Y X)).trans (card_union_le _ _))
  rw [Nat.cast_add] at hc
  apply sub_le_iff_le_add.mpr
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hl.le)
    (show (0:ℝ) ≤ X by positivity)).trans ?_
  rw [add_mul,add_div]
  exact add_le_add le_rfl (square_tail_scaled hx Y)

/-- Prime-scale density after imposing every odd-prime square exclusion. -/
theorem exact_square_scaled (d : ℕ) (hd : Odd d) :
    Tendsto (fun X : ℕ => ((exactSquareSet d X).card:ℝ)*log X/X) atTop (𝓝 (rho d)) := by
  have hA : Tendsto (fun Y => artinPartial Y * squareFactor d) atTop (𝓝 (rho d)) :=
    artin_limit.mul_const _
  have hY : Tendsto (fun Y : ℕ => (Y:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun Y : ℕ => (Y:ℝ))
      (fun Y => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ht := hA.sub ((tendsto_const_nhds (x:=(576:ℝ))).div_atTop hY)
  rw [sub_zero] at ht
  have he : Tendsto (fun X : ℕ => (eighthRoot X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp eighth_tendsto
  have herr := (tendsto_const_nhds (x:=(56:ℝ))).div_atTop he
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨Y,hY,hle⟩ := ((ht.eventually_const_lt hl).and (eventually_ge_atTop d)).exists
    have h := (squareRoot_finite d Y hd hle).sub ((tendsto_const_nhds (x:=576/((Y:ℝ)+1))).add herr)
    rw [add_zero] at h
    filter_upwards [h.eventually_const_lt hY,eventually_gt_atTop 1] with X hX hx
    exact hX.trans_le (exact_square_scaled_ge d hx Y)
  · intro u hu
    obtain ⟨Y,hY,hle⟩ := ((hA.eventually_lt_const hu).and (eventually_ge_atTop d)).exists
    filter_upwards [(squareRoot_finite d Y hd hle).eventually_lt_const hY,eventually_gt_atTop 1] with X hX hx
    exact (exact_square_scaled_le d hx Y).trans_lt hX

/-- Relative density among all prime predecessors. -/
theorem exact_square_density (d : ℕ) (hd : Odd d) :
    Tendsto (fun X : ℕ => ((exactSquareSet d X).card:ℝ)/X.primeCounting) atTop (𝓝 (rho d)) := by
  have hπ : Tendsto (fun X : ℕ => (X.primeCounting : ℝ) * log X / X) atTop (𝓝 1) := by
    have hne : ∀ᶠ x : ℝ in atTop, x / log x ≠ 0 := by
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact (div_pos (by linarith) (log_pos hx)).ne'
    apply (((isEquivalent_iff_tendsto_one hne).mp Nat.isEquivalent_primeCounting).comp
      tendsto_natCast_atTop_atTop).congr
    intro X
    simp only [Function.comp_apply,Pi.div_apply,Nat.floor_natCast,div_div_eq_mul_div]
  have ht := (exact_square_scaled d hd).div hπ one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1] with X hx
  have hlog := log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  rw [Pi.div_apply,mul_div_assoc _ (log X) (X:ℝ),mul_div_assoc _ (log X) (X:ℝ)]
  exact mul_div_mul_right _ _ (show log X / X ≠ 0 by positivity)

end MooreDensity
end
