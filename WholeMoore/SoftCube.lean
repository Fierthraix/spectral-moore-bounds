module

public import SoftTriple

/-!
# A rectangular upper sieve with fractional local exclusions
-/

@[expose] public section
namespace MooreDensity.Soft
noncomputable section


open Finset

variable {P : Finset ℕ} {D : ℕ} {g : ℕ → ℝ} {B : ℕ → ℕ → ℕ → ℕ → ℝ}

theorem Triple.single (h : Triple P g B) {i : PairIndex} (hi : i ∈ pairs P D)
    (U V W : ℕ) :
    (∑ u ∈ range U, ∑ v ∈ range V, ∑ w ∈ range W, pair g (B u v w) i) ≤
      (U:ℝ)*V*W*termMean g i + 2*(D:ℝ)^4*((U:ℝ)*V+U*W+V*W) := by
  let F u v w := pair g (B u v w) i
  let d := per 2 i
  obtain ⟨hd,hle⟩ := per_range h.prime hi 2
  have hp (u v : ℕ) : Period d (F u v) := by
    intro w w' hw
    exact prod_congr rfl fun p hp => congrArg (aff i.1 i.2 p (g p))
      (h.last p (support_sub hi hp) _ _ _ _
        (hw.of_dvd (dvd_prod_of_mem (fun q : ℕ => q^2) hp)))
  have hb (u v w : ℕ) : |F u v w| ≤ 1 :=
    pair_bound hi h.bound (fun p hp => h.bit p hp u v w)
  obtain ⟨hi₁,hi₂⟩ := h.moment i.1 i.2 (support_sub hi)
  have hin (u v u' v' : ℕ) (hu : u ≡ u' [MOD d]) (hv : v ≡ v' [MOD d]) :
      avg d (F u v) = avg d (F u' v') :=
    congrArg (fun z : ℝ => z/d) (hi₁ u v u' v' hu hv)
  have hm : cubeMean d F = termMean g i := by
    have hh : (∑ u ∈ range d, ∑ v ∈ range d, ∑ w ∈ range d, F u v w) =
        (d:ℝ)^3*termMean g i := hi₂
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    simp only [cubeMean,avg,div_eq_mul_inv,← sum_mul,hh]
    field_simp
  have H := cube_upper hd F hp hb hin U V W
  rw [hm] at H
  apply H.trans
  have hle' : (d:ℝ) ≤ (D:ℝ)^4 := by exact_mod_cast hle
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle' (by norm_num)) (by positivity)) _


theorem Triple.bound_sift (h : Triple P g B) (hD : 1 ≤ D)
    {U V W L : ℕ} (hL : 0 < L) (hu : L ≤ U) (hv : L ≤ V) (hw : L ≤ W)
    : (∑ u ∈ range U, ∑ v ∈ range V, ∑ w ∈ range W, survive P (B u v w)) ≤ (U:ℝ)*V*W*(1/weightMass P g D + 6*(D:ℝ)^6/L) := by
  let H := weightMass P g D
  have hH := weightMass_ge_one hD h.bound
  have hp : 0 < H := by unfold H; linarith
  have ha : ((pairs P D).card:ℝ) ≤ (D:ℝ)^2 := by
    rw [pairs,card_product,sq,Nat.cast_mul]
    have : ((shortSets P D).card:ℝ) ≤ D := by exact_mod_cast shortSets_card h.prime
    gcongr
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  calc
    _ ≤ ∑ u ∈ range U, ∑ v ∈ range V, ∑ w ∈ range W, mass P g D (B u v w) := by
      simp only [sum_mul]
      exact sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun w _ =>
        lower g D (B u v w) (fun p hp => h.bit p hp u v w)
    _ = ∑ i ∈ pairs P D, ∑ u ∈ range U, ∑ v ∈ range V, ∑ w ∈ range W, pair g (B u v w) i := by
      unfold mass
      rw [sum_comm (s := pairs P D)]
      apply sum_congr rfl
      intro u _
      rw [sum_comm (s := pairs P D)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ i ∈ pairs P D, ((U:ℝ)*V*W*termMean g i + 2*(D:ℝ)^4*((U:ℝ)*V+U*W+V*W)) :=
      sum_le_sum fun _ hi => h.single hi U V W
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,termMean_sum,sum_const,nsmul_eq_mul]
      exact cube_cost _ _ _ _ hL hu hv hw hH _ ha

end
end MooreDensity.Soft

