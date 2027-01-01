module

public import DyadicSeries

/-!
# A dyadic rectangle estimate implies a hyperbolic counting estimate

Only the fixed-cutoff hypothesis uses information near a coordinate axis.
All inequalities and limits are over the counting weights as supplied.
-/

@[expose] public section

namespace MooreDensity

open Filter Topology Finset

private noncomputable def diagonal (A : ℕ → ℕ → ℝ) (L n : ℕ) : ℝ :=
  ∑ i ∈ Icc L (n / 2), rect A i (n - i)

private theorem rect_nonneg (A : ℕ → ℕ → ℝ) (hA : ∀ x z, 0 ≤ A x z) (i j : ℕ) :
    0 ≤ rect A i j :=
  sum_nonneg fun x _ => sum_nonneg fun z _ => hA x z

private theorem rect_le_boundary (A : ℕ → ℕ → ℝ) (hA : ∀ x z, 0 ≤ A x z) (i j : ℕ) :
    rect A i j ≤ boundary A (2 ^ (i + 1)) (2 ^ (i + j + 2)) := by
  let X := 2 ^ (i + j + 2)
  let f (x z : ℕ) := if x * z ≤ X ∧ x < 2 ^ (i + 1) then A x z else 0
  have hf (x z : ℕ) : 0 ≤ f x z := by unfold f; split; exact hA _ _; exact le_rfl
  have hsub (k : ℕ) (h : k ≤ i + j) : Ico (2 ^ k) (2 ^ (k + 1)) ⊆ range (X + 1) := by
    intro a ha
    have he : 2 ^ (k + 1) ≤ X := Nat.pow_le_pow_right (by decide) (by omega)
    exact mem_range.mpr (by have := (mem_Ico.mp ha).2; omega)
  have hxz (x z : ℕ) (hx : x ∈ Ico (2 ^ i) (2 ^ (i + 1)))
      (hz : z ∈ Ico (2 ^ j) (2 ^ (j + 1))) : f x z = A x z := by
    have hle : x * z ≤ X := by
      unfold X
      rw [show i + j + 2 = (i + 1) + (j + 1) by omega, pow_add]
      exact Nat.mul_le_mul (mem_Ico.mp hx).2.le (mem_Ico.mp hz).2.le
    exact ite_eq_left ⟨hle, (mem_Ico.mp hx).2⟩
  calc
    _ = ∑ x ∈ Ico (2 ^ i) (2 ^ (i + 1)), ∑ z ∈ Ico (2 ^ j) (2 ^ (j + 1)), f x z :=
      sum_congr rfl fun x hx => sum_congr rfl fun z hz => (hxz x z hx hz).symm
    _ ≤ ∑ x ∈ Ico (2 ^ i) (2 ^ (i + 1)), ∑ z ∈ range (X + 1), f x z :=
      sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (hsub j (by omega))
        (fun z _ _ => hf x z)
    _ ≤ ∑ x ∈ range (X + 1), ∑ z ∈ range (X + 1), f x z :=
      sum_le_sum_of_subset_of_nonneg (hsub i (by omega))
        (fun x _ _ => sum_nonneg fun z _ => hf x z)
    _ = _ := rfl

private theorem fixed_rect (A : ℕ → ℕ → ℝ) (hA : ∀ x z, 0 ≤ A x z)
    (hsmall : ∀ t, Tendsto (fun X : ℕ => (Real.log X / X) * boundary A t X) atTop (𝓝 0))
    (i : ℕ) :
    Tendsto (fun j : ℕ => (j : ℝ) * (rect A i j / (2 : ℝ) ^ (i + j))) atTop (𝓝 0) := by
  let t := 2 ^ (i + 1)
  have htop : Tendsto (fun j : ℕ => (2 : ℕ) ^ (i + j + 2)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun j : ℕ => (2 : ℕ) ^ j)
    · intro j
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlim := ((hsmall t).comp htop).const_mul (4 / Real.log 2)
  rw [mul_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · intro j
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (rect_nonneg A hA i j) (by positivity))
  · intro j
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    let X := (2 : ℕ) ^ (i + j + 2)
    have hle : (j : ℝ) ≤ ((i + j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ i + j + 2)
    calc
      _ ≤ ((i + j + 2 : ℕ) : ℝ) * (boundary A t X / (2 : ℝ) ^ (i + j)) :=
        mul_le_mul hle (div_le_div_of_nonneg_right (rect_le_boundary A hA i j) (by positivity))
          (div_nonneg (rect_nonneg A hA _ _) (by positivity)) (Nat.cast_nonneg _)
      _ = _ := by
        change _ = 4 / Real.log 2 * (Real.log (X : ℝ) / X * boundary A t X)
        have hp : (X : ℝ) = 2 ^ (i + j + 2) := by norm_num [X]
        rw [hp, Real.log_pow, pow_add (2 : ℝ) (i + j) 2]
        field_simp
        ring

private theorem diagonal_limit (A : ℕ → ℕ → ℝ) (L : ℕ) (hL : 1 ≤ L)
    (C : ℝ) (hC : 0 ≤ C) (hA : ∀ x z, 0 ≤ A x z)
    (hbox : ∀ i j, L ≤ i → i ≤ j →
      rect A i j ≤ C * (2 : ℝ) ^ (i + j) / ((i : ℝ) ^ (3 / 2 : ℝ) * (j : ℝ)))
    (hsmall : ∀ t, Tendsto (fun X : ℕ => (Real.log X / X) * boundary A t X) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((n : ℝ) / 2 ^ n) * diagonal A L n) atTop (𝓝 0) := by
  let F (i j : ℕ) := if L ≤ i then rect A i j / (2 : ℝ) ^ (i + j) else 0
  have hF (i j : ℕ) (_ : 1 ≤ i) (_ : 1 ≤ j) (hij : i ≤ j) :
      0 ≤ F i j ∧ F i j ≤ C * (i : ℝ) ^ (-(3 / 2 : ℝ)) / j := by
    by_cases hi : L ≤ i
    · rw [show F i j = _ from ite_eq_left hi]
      refine ⟨div_nonneg (rect_nonneg A hA _ _) (by positivity), ?_⟩
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ (i + j))).mpr
      refine (hbox i j hi hij).trans_eq ?_
      rw [Real.rpow_neg (Nat.cast_nonneg _)]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · rw [show F i j = 0 from ite_eq_right hi]
      exact ⟨le_rfl, by positivity⟩
  have hfixed (i : ℕ) (_ : 1 ≤ i) : Tendsto (fun j : ℕ => (j : ℝ) * F i j) atTop (𝓝 0) := by
    by_cases hi : L ≤ i
    · simpa only [F, ite_eq_left hi] using fixed_rect A hA hsmall i
    · simp [F, hi]
  apply (dyadic_tail F C hC hF hfixed).congr'
  refine Eventually.of_forall fun n => ?_
  change (∑ i ∈ Icc 1 (n / 2), (n : ℝ) * F i (n - i)) = _
  have he : (Icc 1 (n / 2)).filter (fun i => L ≤ i) = Icc L (n / 2) := by
    ext i
    simp only [mem_filter, mem_Icc]
    omega
  simp only [F, mul_ite, mul_zero, ← sum_filter, he, diagonal, mul_sum]
  apply sum_congr rfl
  intro i hi
  have h := mem_Icc.mp hi
  rw [show i + (n - i) = n by omega]
  ring

/-- Index each pair by the sum of its binary logarithms and its first logarithm. -/
private def boxIndex (w : ℕ × ℕ) : Σ _ : ℕ, Σ _ : ℕ, ℕ × ℕ :=
  ⟨Nat.log 2 w.1 + Nat.log 2 w.2, ⟨Nat.log 2 w.1, w⟩⟩

private theorem cover (A : ℕ → ℕ → ℝ) (hA : ∀ x z, 0 ≤ A x z)
    (hsupp : ∀ x z, A x z ≠ 0 → 0 < x ∧ x ≤ z) (L X : ℕ) :
    below A X ≤ boundary A (2 ^ L) X +
      ∑ k ∈ range (Nat.log 2 X + 1), diagonal A L k := by
  let S := ((range (X + 1)) ×ˢ range (X + 1)).filter
    (fun w => w.1 * w.2 ≤ X ∧ 2 ^ L ≤ w.1 ∧ w.1 ≤ w.2)
  let d (i : ℕ) := Ico (2 ^ i) (2 ^ (i + 1))
  let T := (range (Nat.log 2 X + 1)).sigma fun k =>
    (Icc L (k / 2)).sigma fun i => (d i) ×ˢ (d (k - i))
  let a (w : ℕ × ℕ) := A w.1 w.2
  let g (r : Σ _ : ℕ, Σ _ : ℕ, ℕ × ℕ) := a r.2.2
  have hsub : image boxIndex S ⊆ T := by
    intro r hr
    obtain ⟨⟨x,z⟩, hm, rfl⟩ := mem_image.mp hr
    obtain ⟨hxz, hL, horder⟩ :
        x * z ≤ X ∧ 2 ^ L ≤ x ∧ x ≤ z := (mem_filter.mp hm).2
    have hx : 0 < x := lt_of_lt_of_le (by positivity) hL
    have hz : 0 < z := hx.trans_le horder
    have hi : L ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by decide) hL
    have hj : Nat.log 2 x ≤ Nat.log 2 z := Nat.log_mono_right horder
    have hbound : Nat.log 2 x + Nat.log 2 z ≤ Nat.log 2 X := by
      apply Nat.le_log_of_pow_le (by decide)
      rw [pow_add]
      exact (Nat.mul_le_mul (Nat.pow_log_le_self 2 hx.ne')
        (Nat.pow_log_le_self 2 hz.ne')).trans hxz
    have hmem (y : ℕ) (hy : 0 < y) : y ∈ d (Nat.log 2 y) :=
      mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hy.ne', Nat.lt_pow_succ_log_self (by decide) y⟩
    simp only [boxIndex, T, mem_sigma, mem_range, mem_Icc, mem_product]
    rw [show Nat.log 2 x + Nat.log 2 z - Nat.log 2 x = Nat.log 2 z by omega]
    exact ⟨by omega, ⟨hi, by omega⟩, hmem x hx, hmem z hz⟩
  have hsum : (∑ w ∈ S, a w) ≤ ∑ r ∈ T, g r := by
    apply sum_le_sum_of_injOn boxIndex _ hsub (fun _ _ => le_rfl)
      (fun r _ _ => hA r.2.2.1 r.2.2.2)
    intro x _ y _ he
    exact congrArg (fun r : Σ _ : ℕ, Σ _ : ℕ, ℕ × ℕ => r.2.2) he
  have hcover : below A X ≤ boundary A (2 ^ L) X + ∑ w ∈ S, a w := by
    unfold S a below boundary
    rw [sum_filter, sum_product, ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro z _
    by_cases h : A x z = 0
    · simp [h]
    · have hxz := (hsupp x z h).2
      by_cases hle : x * z ≤ X
      · by_cases hlt : x < 2 ^ L
        · simp [hle, hlt, not_le.mpr hlt]
        · simp [hle, hlt, le_of_not_gt hlt, hxz]
      · simp [hle]
  refine hcover.trans (add_le_add le_rfl (hsum.trans_eq ?_))
  simp only [T, g, a, d, sum_sigma, sum_product, diagonal, rect]

/-- Hyperbolic counting from the rectangular 3/2 bound and fixed-width boundary estimates. -/
theorem dyadic_count (A : ℕ → ℕ → ℝ) (I₀ : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ x z, 0 ≤ A x z) (hsupp : ∀ x z, A x z ≠ 0 → 0 < x ∧ x ≤ z)
    (hbox : ∀ i j, I₀ ≤ i → i ≤ j → 1 ≤ i →
      rect A i j ≤ C * (2 : ℝ) ^ (i + j) / ((i : ℝ) ^ (3 / 2 : ℝ) * (j : ℝ)))
    (hsmall : ∀ t, Tendsto (fun X : ℕ => (Real.log X / X) * boundary A t X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (Real.log X / X) * below A X) atTop (𝓝 0) := by
  let L := max I₀ 1
  have hL : 1 ≤ L := le_max_right _ _
  have hD (n : ℕ) : 0 ≤ diagonal A L n := sum_nonneg fun i _ => rect_nonneg A hA i _
  have h0 : diagonal A L 0 = 0 := by
    have hem : Icc L (0 / 2) = ∅ := Icc_eq_empty_of_lt (by omega)
    simp only [diagonal, hem, sum_empty]
  have hdiag := diagonal_limit A L hL C hC hA
    (fun i j hi hij => hbox i j ((le_max_left _ _).trans hi) hij (hL.trans hi)) hsmall
  have hagg := dyadic_series (diagonal A L) hD h0 hdiag
  have hall := dyadic_transfer (fun n => ∑ k ∈ range (n + 1), diagonal A L k)
    (fun _ => sum_nonneg fun k _ => hD k) hagg
  have hlim := (hsmall (2 ^ L)).add hall
  rw [add_zero] at hlim
  have hlog (X : ℕ) (hX : 1 ≤ X) : 0 ≤ Real.log X / X :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hX)) (Nat.cast_nonneg _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [eventually_ge_atTop 1] with X hX
    apply mul_nonneg (hlog X hX)
    exact sum_nonneg fun x _ => sum_nonneg fun z _ => by split; exact hA _ _; exact le_rfl
  · filter_upwards [eventually_ge_atTop 1] with X hX
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (cover A hA hsupp L X) (hlog X hX)

end MooreDensity
