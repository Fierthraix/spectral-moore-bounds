module

public import PlusAdmissible
public import PlusBoundary
public import DyadicCount

/-!
# Odd nonsquare class sizes when the degree is divisible by four under a uniform dyadic rectangle estimate

Counting both orientations covers all factorizations m = xz.
The small-divisor term counts a given m at most T times per
orientation, by recording the shorter factor together with m.
-/

@[expose] public section
noncomputable section
namespace MooreDensity

open Finset Filter Asymptotics Boundary
open scoped Classical Topology

private def weight (flip : Bool) (u v : ℕ) : ℝ :=
  if u ≤ v ∧ plusOrient flip u v then 1 else 0

private theorem orient_pos {flip : Bool} {u v : ℕ} (h : plusOrient flip u v) :
    0 < u ∧ 0 < v := by
  unfold plusOrient at h
  split at h
  · exact ⟨h.2.2.2.1,h.1.pos⟩
  · exact ⟨h.1.pos,h.2.2.2.1⟩

private theorem weight_nonneg (flip : Bool) (u v : ℕ) : 0 ≤ weight flip u v := by
  unfold weight
  split <;> norm_num

private theorem weight_support (flip : Bool) (u v : ℕ) (h : weight flip u v ≠ 0) :
    0 < u ∧ u ≤ v := by
  unfold weight at h
  split at h
  next h' => exact ⟨(orient_pos h'.2).1,h'.1⟩
  next => contradiction

private theorem weight_rect (flip : Bool) (i j : ℕ) :
    rect (weight flip) i j ≤ ((plusBoxPairs flip i j).card : ℝ) := by
  rw [plusBoxPairs,← sum_boole, sum_product, rect]
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  unfold weight
  split
  next h => rw [ite_eq_left h.2]
  next => split <;> norm_num

private def pairs (flip : Bool) (T X : ℕ) : Finset (ℕ × ℕ) :=
  ((range (X+1)) ×ˢ (range (X+1))).filter fun w =>
    w.1*w.2 ≤ X ∧ w.1<T ∧ w.1≤w.2 ∧ plusOrient flip w.1 w.2

private theorem mem_pairs {flip : Bool} {u v T X : ℕ} :
    (u,v) ∈ pairs flip T X ↔ u*v ≤ X ∧ u<T ∧ u≤v ∧ plusOrient flip u v := by
  rw [pairs,mem_filter]
  constructor
  · exact fun h => h.2
  · rintro ⟨hx,ht,huv,h⟩
    obtain ⟨hu,hv⟩ := orient_pos h
    exact ⟨mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ hv).trans hx)),
       mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ hu).trans hx))⟩,
       hx,ht,huv,h⟩

private theorem weight_boundary (flip : Bool) (T X : ℕ) :
    boundary (weight flip) T X = ((pairs flip T X).card : ℝ) := by
  rw [pairs,← sum_boole,sum_product,boundary]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  unfold weight
  simp only [← ite_and, and_assoc]

private theorem weight_below (flip : Bool) (X : ℕ) :
    below (weight flip) X = ((pairs flip (X+1) X).card : ℝ) := by
  rw [← weight_boundary,below,boundary]
  apply sum_congr rfl
  intro u hu
  simp only [mem_range.mp hu, and_true]

private theorem weight_boundary_le (flip : Bool) (T X : ℕ) :
    boundary (weight flip) T X ≤ (T:ℝ) * ((plusBoundary T X).card : ℝ) := by
  rw [weight_boundary,← Nat.cast_mul]
  apply Nat.cast_le.mpr
  rw [← show (range T ×ˢ plusBoundary T X).card = T * (plusBoundary T X).card by
    rw [card_product,card_range]]
  apply card_le_card_of_injOn (fun w => (w.1,w.1*w.2))
  · rintro ⟨u,v⟩ h
    obtain ⟨hx,ht,-,ho⟩ := mem_pairs.mp h
    obtain ⟨hu,hv⟩ := orient_pos ho
    refine mem_product.mpr ⟨mem_range.mpr ht,mem_plusBoundary.mpr
      ⟨Nat.mul_pos hu hv,hx,?_,?_⟩⟩
    · change (2*(u*v)-1).Prime
      unfold plusOrient at ho
      split at ho
      · rw [mul_comm u v,← mul_assoc]
        exact ho.2.2.2.2.2.2
      · rw [← mul_assoc]
        exact ho.2.2.2.2.2.2
    · unfold plusOrient at ho
      split at ho
      · exact ⟨v,u,mul_comm u v,ho.1,ho.2.1,ho.2.2.1,ho.2.2.2.1,ho.2.2.2.2.1,
        ho.2.2.2.2.2.1,Or.inr ht⟩
      · exact ⟨u,v,rfl,ho.1,ho.2.1,ho.2.2.1,ho.2.2.2.1,ho.2.2.2.2.1,
        ho.2.2.2.2.2.1,Or.inl ht⟩
  · rintro ⟨u,v⟩ h ⟨u',v'⟩ _ e
    obtain ⟨rfl,he⟩ := Prod.mk.inj e
    exact Prod.ext rfl (Nat.mul_left_cancel (orient_pos (mem_pairs.mp h).2.2.2).1 he)

private theorem weight_small (flip : Bool) (T : ℕ) :
    Tendsto (fun X : ℕ => (Real.log X / X) * boundary (weight flip) T X) atTop (𝓝 0) := by
  have h := (plus_fixed_little T).tendsto_div_nhds_zero.const_mul (T:ℝ)
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [eventually_gt_atTop 1] with X hx
    have hl := Real.log_pos (show (1:ℝ)<X by exact_mod_cast hx)
    rw [weight_boundary]
    positivity
  · filter_upwards [eventually_gt_atTop 1] with X hx
    have hl := Real.log_pos (show (1:ℝ)<X by exact_mod_cast hx)
    refine (mul_le_mul_of_nonneg_left (weight_boundary_le flip T X)
      (show (0:ℝ) ≤ Real.log X / X by positivity)).trans ?_
    rw [div_div_eq_mul_div]
    exact le_of_eq (by ring)

private theorem selected_le (X : ℕ) :
    ((selected plusBad X).card : ℝ) ≤ below (weight false) X + below (weight true) X := by
  let f (w : ℕ × ℕ) := w.1*w.2
  have h : selected plusBad X ⊆
      ((pairs false (X+1) X).image f) ∪ ((pairs true (X+1) X).image f) := by
    intro m hm
    obtain ⟨hm,hp,x,z,rfl,hx,hxo,hze,hz,hn,hl⟩ := mem_selected.mp hm
    have hu := (mem_Icc.mp hm).2
    have ha : plusAdmissible x z := ⟨hx,hxo,hze,hz,hn,hl,by rw [mul_assoc]; exact hp⟩
    rcases le_total x z with h|h
    · have ht := (Nat.le_mul_of_pos_right x hz).trans hu
      exact mem_union.mpr (Or.inl (mem_image.mpr
        ⟨(x,z),mem_pairs.mpr ⟨hu,Nat.lt_succ_of_le ht,h,ha⟩,rfl⟩))
    · have ht := (Nat.le_mul_of_pos_left z hx.pos).trans hu
      exact mem_union.mpr (Or.inr (mem_image.mpr
        ⟨(z,x),mem_pairs.mpr ⟨by rwa [mul_comm],Nat.lt_succ_of_le ht,h,ha⟩,mul_comm z x⟩))
  rw [weight_below,weight_below,← Nat.cast_add]
  exact Nat.cast_le.mpr ((card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le)))

private theorem odd_of_below
    (hb : ∀ flip : Bool, Tendsto (fun X : ℕ => (Real.log X / X) * below (weight flip) X)
      atTop (𝓝 0)) : Sparse plusBad := by
  have h := (hb false).add (hb true)
  rw [add_zero] at h
  apply (isLittleO_iff_tendsto' ?_).mpr
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · filter_upwards [eventually_gt_atTop 1] with X hx
      have hl := Real.log_pos (show (1:ℝ)<X by exact_mod_cast hx)
      positivity
    · filter_upwards [eventually_gt_atTop 1] with X hx
      have hl := Real.log_pos (show (1:ℝ)<X by exact_mod_cast hx)
      rw [← mul_add,div_div_eq_mul_div]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (selected_le X)
        (show (0:ℝ) ≤ Real.log X / X by positivity))
      exact le_of_eq (by ring)
  · filter_upwards [eventually_gt_atTop 1] with X hx
    have hl := Real.log_pos (show (1:ℝ)<X by exact_mod_cast hx)
    exact fun hzero => False.elim ((div_pos (by positivity : 0 < (X:ℝ)) hl).ne' hzero)

/-- Conditional only on the two uniform dyadic rectangle estimates. -/
theorem plus_little (h : plusRectangleBound) :
    Sparse plusBad := by
  obtain ⟨C,hC,I,hbox⟩ := h
  apply odd_of_below
  intro flip
  exact dyadic_count (weight flip) I C hC.le (weight_nonneg flip) (weight_support flip)
    (fun i j hi hij _ => (weight_rect flip i j).trans (hbox flip i j hi hij))
    (weight_small flip)

end MooreDensity
end
