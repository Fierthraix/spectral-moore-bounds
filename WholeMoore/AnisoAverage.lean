module

public import Average
public import AnisoSum

/-!
# Combining the fixed-coordinate bounds with multiplicative averaging

In the long range the dyadic average supplies the missing exponent. The
two possible weights give the same total exponent 201/100. In the short
range the primary box bound alone costs a factor at most four.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox

open Finset

private theorem both_averages :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℝ, z = 1/4 ∨ z = 1/2 → ∀ i : ℕ,
      (∑ m ∈ Ico (2^i) (2^(i+1)), averageWeight 20 z m) ≤
        B*(2:ℝ)^i/(1+(i:ℝ))^(1-z) := by
  obtain ⟨a,ha,h₁⟩ := average 20 (1/4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b,hb,h₂⟩ := average 20 (1/2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨a+b,by positivity,fun z hz i => ?_⟩
  rcases hz with rfl|rfl
  · apply (h₁ i).trans
    gcongr
    linarith
  · apply (h₂ i).trans
    gcongr
    linarith

private theorem transfer {z : ℝ} (hz : 1/4 ≤ z) {i M : ℕ} (hi : i ≤ M) :
    (1+(i:ℝ))^(3/4:ℝ)*(1+(M:ℝ))^(63/50:ℝ) ≤
      (1+(i:ℝ))^(1-z)*(1+(M:ℝ))^(7/4+z-37/50) := by
  have h : (1+(i:ℝ))^(z-1/4) ≤ (1+(M:ℝ))^(z-1/4) :=
    Real.rpow_le_rpow (by positivity) (add_le_add_right (Nat.cast_le.mpr hi) 1)
      (sub_nonneg.mpr hz)
  rw [show (3/4:ℝ) = (1-z)+(z-1/4) by ring,
    show (7/4+z-37/50:ℝ) = (z-1/4)+63/50 by ring,
    Real.rpow_add (by positivity),Real.rpow_add (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)

/-- One constant works in both orientations and at every scale. -/
theorem aniso_average (C : ℝ) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (i j d : ℕ), 2*i+2 ≤ min j d →
      ∀ z : ℝ, z = 1/4 ∨ z = 1/2 → ∀ S : ℕ → Finset ℕ,
      (∀ m ∈ Ico (2^i) (2^(i+1)), ((S m).card : ℝ) ≤
        C*m*(2:ℝ)^(j+d)*averageWeight 20 z m/(1+((min j d:ℕ):ℝ))^(7/4+z-37/50)) →
      (((Ico (2^i) (2^(i+1))).biUnion S).card : ℝ) ≤
        C'*(2:ℝ)^(2*i+j+d)/((1+(i:ℝ))^(3/4:ℝ)*(1+((min j d:ℕ):ℝ))^(63/50:ℝ)) := by
  obtain ⟨B,hB,havg⟩ := both_averages
  refine ⟨2*C*B,by positivity,fun i j d hi z hz S hS => ?_⟩
  have hz' : 1/4 ≤ z := by rcases hz with rfl|rfl <;> norm_num
  let L := (1+((min j d:ℕ):ℝ))^(7/4+z-37/50)
  have hL : 0 < L := by unfold L; positivity
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ m ∈ Ico (2^i) (2^(i+1)),
        (C*(2:ℝ)^(i+1)*(2:ℝ)^(j+d)/L)*averageWeight 20 z m := by
      apply sum_le_sum
      intro m hm
      have h : (m:ℝ) ≤ (2:ℝ)^(i+1) := by exact_mod_cast (mem_Ico.mp hm).2.le
      have hw := Average.nonneg (by norm_num : (0:ℝ) ≤ 20) (by linarith : 0 < z) m
      apply (hS m hm).trans
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hC.le) (by positivity)) hw) hL.le
    _ ≤ (C*(2:ℝ)^(i+1)*(2:ℝ)^(j+d)/L) * (B*(2:ℝ)^i/(1+(i:ℝ))^(1-z)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (havg z hz i) (by positivity)
    _ = (2*C*B)*(2:ℝ)^(2*i+j+d)/((1+(i:ℝ))^(1-z)*L) := by
      rw [div_mul_div_comm,mul_comm L,pow_succ,pow_add (2:ℝ) (2*i+j),
        pow_add (2:ℝ) (2*i),two_mul i,pow_add (2:ℝ) i,pow_add (2:ℝ) j]
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (transfer hz' (by omega : i ≤ min j d))

private theorem short_denom {i M : ℕ} (h : M < 2*i+2) :
    (1+(i:ℝ))^(201/100-63/50:ℝ)*(1+(M:ℝ))^(63/50:ℝ) ≤
      4*(1+(i:ℝ))^(201/100:ℝ) := by
  have h' : 1+(M:ℝ) ≤ 2*(1+(i:ℝ)) := by
    exact_mod_cast (show 1+M ≤ 2*(1+i) by omega)
  have hh : (2:ℝ)^(63/50:ℝ) ≤ 4 := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (63/50:ℝ) ≤ (2:ℕ))) ?_
    rw [Real.rpow_natCast]
    norm_num
  calc
    _ ≤ (1+(i:ℝ))^(201/100-63/50:ℝ) * (2*(1+(i:ℝ)))^(63/50:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h' (by norm_num))
        (by positivity)
    _ ≤ (1+(i:ℝ))^(201/100-63/50:ℝ) * (4*(1+(i:ℝ))^(63/50:ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity))
        (by positivity)
    _ = _ := by
      rw [mul_left_comm,← Real.rpow_add (by positivity),sub_add_cancel]

/-- The first box estimate implies the second when the scales are close. -/
theorem aniso_short {C : ℝ} (hC : 0 ≤ C) {i j d : ℕ} (hi : i ≤ min j d)
    (hs : min j d < 2*i+2) {x : ℝ}
    (hbox : x ≤ C*(2:ℝ)^(2*i+j+d)/(1+((min i (max j d):ℕ):ℝ))^(201/100:ℝ)) :
    x ≤ (4*C)*(2:ℝ)^(2*i+j+d)/
      ((1+(i:ℝ))^(201/100-63/50:ℝ)*(1+((min j d:ℕ):ℝ))^(63/50:ℝ)) := by
  rw [min_eq_left (show i ≤ max j d by omega)] at hbox
  apply hbox.trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (short_denom hs) (by positivity))
  exact le_of_eq (by ring)

/-- Direct interface to the summability theorem. Each long box can have its
own orientation and its own cover by fixed-coordinate sets. -/
theorem aniso_counting {A : ℕ → ℕ → ℕ → Finset ℕ} {B C : ℝ} (hB : 0 ≤ B) (hC : 0 < C)
    (hbox : ∀ i j d : ℕ, ((A i j d).card : ℝ) ≤
      B*(2:ℝ)^(2*i+j+d)/(1+((min i (max j d):ℕ):ℝ))^(201/100:ℝ))
    (hfixed : ∀ i j d : ℕ, 2*i+2 ≤ min j d → ∃ (z : ℝ) (S : ℕ → Finset ℕ),
      (z = 1/4 ∨ z = 1/2) ∧ A i j d ⊆ (Ico (2^i) (2^(i+1))).biUnion S ∧
      ∀ m ∈ Ico (2^i) (2^(i+1)), ((S m).card : ℝ) ≤
        C*m*(2:ℝ)^(j+d)*averageWeight 20 z m/(1+((min j d:ℕ):ℝ))^(7/4+z-37/50))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ X : ℕ, 1 ≤ X → ((anisoTail A X M).card : ℝ) ≤ ε*X := by
  obtain ⟨D,hD,havg⟩ := aniso_average C hC
  refine aniso_sum (by positivity : 0 ≤ 4*B+D) ?_ ?_ ε hε
  · intro i j d
    apply (hbox i j d).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (by positivity)) (by positivity)
  · intro i j d hi
    rcases lt_or_ge (min j d) (2*i+2) with hs|hl
    · apply (aniso_short hB hi hs (hbox i j d)).trans
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
        (by positivity)) (by positivity)
    · obtain ⟨z,S,hz,hsub,hS⟩ := hfixed i j d hl
      apply le_trans (Nat.cast_le.mpr (card_le_card hsub))
      apply (havg i j d hl z hz S hS).trans
      rw [show (201/100-63/50:ℝ) = 3/4 by norm_num]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
        (by positivity)) (by positivity)

end MooreDensity.DetBox
end
