module

public import FullTriples

/-!
# A certified two-sided interval for the density

An independent lower bound uses the first two inclusion-exclusion sums.
For a degree occurring in m progressions, (3m−m²)/2 contributes one
when m is 1 or 2 and is nonpositive for m ≥ 3.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox.Full

open Finset Filter
open scoped Topology Classical

def lowerCost (B : ℕ) : ℚ :=
  (3 * (∑ i ∈ idx B, mass (entry i)) -
    ∑ i ∈ idx B, ∑ j ∈ idx B, mass (merge (entry i) (entry j))) / 2

theorem first_twenty : 1184925/1000000000 ≤ lowerCost 20 := by decide +kernel

private def mark (P : ℕ → Prop) (k : ℕ) : ℝ := if P k then 1 else 0

private theorem freq_mark (P : ℕ → Prop) (X : ℕ) :
    freq P X = (∑ k ∈ Icc 1 X, mark P k) / X := by
  simp only [freq,picked,mark,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

private theorem pointwise (B k : ℕ) :
    3 * (∑ i ∈ idx B, mark (hit (entry i)) k) -
      (∑ i ∈ idx B, ∑ j ∈ idx B, mark (hit (merge (entry i) (entry j))) k) ≤
      2 * mark pattern k := by
  let m := ((idx B).filter (fun i => hit (entry i) k)).card
  have hm : (∑ i ∈ idx B, mark (hit (entry i)) k) = (m:ℝ) := by
    simp only [mark,← sum_filter,sum_const,nsmul_eq_mul,mul_one,m]
  have he (i j : Index) :
      mark (hit (merge (entry i) (entry j))) k =
        mark (hit (entry i)) k * mark (hit (entry j)) k := by
    simp only [mark,hit_merge]
    split_ifs <;> simp_all
  simp only [he,← mul_sum,← sum_mul,hm]
  by_cases hz : m = 0
  · rw [hz,Nat.cast_zero,mul_zero,mul_zero,sub_self]
    unfold mark; split <;> norm_num
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
  obtain ⟨hi,hw⟩ := mem_filter.mp hi
  have h := initial_sub (B := B) (k := k) ⟨i,hi,hw⟩
  rw [mark,ite_eq_left h]
  by_cases h₁ : m = 1
  · rw [h₁]; norm_num
  have hh : 2 ≤ (m:ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
  nlinarith

private theorem weighted_count (B X : ℕ) :
    3 * (∑ i ∈ idx B, freq (hit (entry i)) X) -
      (∑ i ∈ idx B, ∑ j ∈ idx B, freq (hit (merge (entry i) (entry j))) X) ≤
      2 * freq pattern X := by
  have h := sum_le_sum (s := Icc 1 X) (fun k _ => pointwise B k)
  simp only [sum_sub_distrib,← mul_sum] at h
  simp only [freq_mark,← sum_div,← mul_div_assoc,← sub_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  conv_lhs =>
    lhs; rhs; rw [sum_comm]
  conv_lhs =>
    rhs; arg 2; ext i; rw [sum_comm]
  conv_lhs =>
    rhs; rw [sum_comm]
  exact h

theorem density_lower {c : ℝ} (hc : Density pattern c) (B : ℕ) :
    (lowerCost B:ℝ) ≤ c := by
  have h₁ := tendsto_finsetSum (idx B)
    (f := fun i => freq (hit (entry i)))
    (a := fun i => (mass (entry i):ℝ))
    (fun i hi => density_hit (valid_idx hi))
  have h₂ := tendsto_finsetSum (idx B)
    (f := fun i X => ∑ j ∈ idx B, freq (hit (merge (entry i) (entry j))) X)
    (a := fun i => ∑ j ∈ idx B, (mass (merge (entry i) (entry j)):ℝ))
    (fun i hi => tendsto_finsetSum (idx B)
      (f := fun j => freq (hit (merge (entry i) (entry j))))
      (a := fun j => (mass (merge (entry i) (entry j)):ℝ))
      (fun j hj => density_hit ((valid_idx hi).merge (valid_idx hj))))
  have h := le_of_tendsto_of_tendsto ((h₁.const_mul 3).sub h₂)
    (hc.const_mul 2) (Eventually.of_forall (weighted_count B))
  unfold lowerCost
  push_cast
  rw [div_le_iff₀ (by norm_num),mul_comm c]
  exact h

/-- The density is for the arithmetic alternative, with each degree counted once. -/
theorem full_bracket : ∃ c : ℝ,
    Tendsto (fun X : ℕ =>
      (((Icc 1 X).filter (fun k => ∃ a, Pythagorean k a)).card:ℝ)/X) atTop (𝓝 c) ∧
      1184925 / 1000000000 ≤ c ∧ c ≤ 1184935 / 1000000000 := by
  obtain ⟨c,hc,hu⟩ := full_density
  have h := (Rat.cast_le (K:=ℝ)).mpr first_twenty
  push_cast at h
  exact ⟨c,hc,h.trans (density_lower hc 20),hu⟩

theorem density_345 : Density (hit (25,9)) (1/900) := by
  have h := density_hit primary_valid
  rw [primary_mass] at h
  push_cast at h
  exact h

/-- The bound 1/843 is valid, and 1/844 is already too small. -/
theorem reciprocal_bracket :
    ∃ c : ℝ, Density pattern c ∧ 1/844 < c ∧ c < 1/843 := by
  obtain ⟨c,hc,hl,hu⟩ := full_bracket
  exact ⟨c,hc,lt_of_lt_of_le (by norm_num) hl,lt_of_le_of_lt hu (by norm_num)⟩

end MooreDensity.DetBox.Full
end
