module

public import ThirdMoment

/-!
# A three-dimensional sieve with cancellation in the last coordinate
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open Finset

variable {P : Finset ℕ} {D : ℕ} {g : ℕ → ℝ} {B : ℕ → ℕ → ℕ → ℕ → ℝ}

theorem cube_cost (U V W L : ℕ) (hL : 0 < L) (hu : L ≤ U) (hv : L ≤ V) (hw : L ≤ W)
    (hH : 1 ≤ (weightMass P g D)) (A : ℕ) (ha : (A:ℝ) ≤ (D:ℝ)^2) :
    let H := weightMass P g D
    (U:ℝ)*V*W*H + A*(2*(D:ℝ)^4*((U:ℝ)*V+U*W+V*W)) ≤
      (U:ℝ)*V*W*(1/H+6*(D:ℝ)^6/L)*H^2 := by
  intro H
  have h1 : 1 ≤ H := hH
  have h2 : 0 < H := by linarith
  have h3 : 1 ≤ H^2 := by nlinarith
  have hl : 0 < (L:ℝ) := by positivity
  have hu' : (L:ℝ) ≤ U := by exact_mod_cast hu
  have hv' : (L:ℝ) ≤ V := by exact_mod_cast hv
  have hw' : (L:ℝ) ≤ W := by exact_mod_cast hw
  have h₁ : ((U:ℝ)*V+U*W+V*W)*L ≤ 3*U*V*W := by
    linarith [mul_le_mul_of_nonneg_left hu' (show 0 ≤ (V:ℝ)*W by positivity),
      mul_le_mul_of_nonneg_left hv' (show 0 ≤ (U:ℝ)*W by positivity),
      mul_le_mul_of_nonneg_left hw' (show 0 ≤ (U:ℝ)*V by positivity)]
  have h₄ : (A:ℝ)*(2*(D:ℝ)^4*((U:ℝ)*V+U*W+V*W)) ≤
      (U:ℝ)*V*W*(6*(D:ℝ)^6/L) := by
    rw [← mul_div_assoc,le_div_iff₀ hl]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (by positivity)) hl.le)
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*(D:ℝ)^6 by positivity)]
  conv_rhs => rw [mul_add,add_mul]
  apply add_le_add
  · exact le_of_eq (by field_simp)
  · exact h₄.trans (le_mul_of_one_le_right (by positivity) h3)

theorem Triple.bound_sift (h : Triple P g B) (hD : 1 ≤ D)
    {U V W L : ℕ} (hL : 0 < L) (hu : L ≤ U) (hv : L ≤ V) (hw : L ≤ W)
    (S : Finset (ℕ × ℕ × ℕ))
    (hs : ∀ w ∈ S, w.1<U ∧ w.2.1<V ∧ w.2.2<W ∧
      ∀ p ∈ P, B w.1 w.2.1 w.2.2 p=0) :
    (S.card:ℝ) ≤ (U:ℝ)*V*W*(1/weightMass P g D + 6*(D:ℝ)^6/L) := by
  let H := weightMass P g D
  have hH := weightMass_ge_one hD h.bound
  have hp : 0 < H := by unfold H; linarith
  let F (w : ℕ × ℕ × ℕ) := ∑ i ∈ pairs P D, term g (B w.1) i w.2.1 w.2.2
  have he (w) (hw : w ∈ S) : F w = H^2 := term_sift (hs w hw).2.2.2
  have hf (w) : 0 ≤ F w := by unfold F; rw [term_sum]; positivity
  have hi : S ⊆ range U ×ˢ range V ×ˢ range W := by
    intro w h
    obtain ⟨h₁,h₂,h₃,_⟩ := hs w h
    simp only [mem_product,mem_range,h₁,h₂,h₃,and_self]
  have ha : ((pairs P D).card:ℝ) ≤ (D:ℝ)^2 := by
    rw [pairs,card_product,sq,Nat.cast_mul]
    have : ((shortSets P D).card:ℝ) ≤ D := by exact_mod_cast shortSets_card h.prime
    gcongr
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  calc
    _ = ∑ w ∈ S, F w := by rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
    _ ≤ ∑ w ∈ range U ×ˢ range V ×ˢ range W, F w :=
      sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => hf _)
    _ = ∑ i ∈ pairs P D, ∑ u ∈ range U, ∑ v ∈ range V, ∑ w ∈ range W, term g (B u) i v w := by
      unfold F
      rw [sum_comm]
      simp only [sum_product]
    _ ≤ ∑ i ∈ pairs P D, ((U:ℝ)*V*W*termMean g i + 2*(D:ℝ)^4*((U:ℝ)*V+U*W+V*W)) :=
      sum_le_sum fun _ hi => h.single hi U V W
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,termMean_sum,sum_const,nsmul_eq_mul]
      exact cube_cost _ _ _ _ hL hu hv hw hH _ ha

end
end MooreDensity

