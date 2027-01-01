module

public import SliverBound
public import ShiftFactor
public import WideCode
public import AnisoAverage

/-!
# Counting the thin slices and summing all dyadic tails
-/

@[expose] public section
namespace MooreDensity.DetBox.Wide
noncomputable section


open Finset
open scoped Classical

private theorem uniform_union {α : Type} (S : Finset α) (f : α → Finset ℕ) (c : ℝ)
    (h : ∀ a ∈ S, ((f a).card:ℝ) ≤ c) :
    ((S.biUnion f).card:ℝ) ≤ S.card*c := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

theorem compressed : ∃ D : ℝ, 0 < D ∧
    ∀ (C : ℝ), 0 < C → ∀ (f : Bool) (e n : ℤ) (i j d m : ℕ) (z : ℕ × ℕ),
      2*i+2 ≤ min j d → m ∈ Ico (2^i) (2^(i+1)) → z ∈ initial f m →
      (e=1 ∨ e= -1) → (n=1 ∨ n= -1) →
      (((pre f e n m z).biUnion (sliver C f e n m j d z)).card:ℝ) ≤
        D*C*(2:ℝ)^(j+d)*averageWeight 20 (digit f) m/
          (1+((min j d:ℕ):ℝ))^(7/4+digit f-37/50) := by
  obtain ⟨D,hD,h⟩ := sliver_bound
  refine ⟨256*D,by positivity,?_⟩
  intro C hC f e n i j d m z hi hm hz he hn
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) (mem_Ico.mp hm).1
  have ha := averageWeight_nonneg f m
  apply le_trans (uniform_union _ _ _ (fun w _ => h C hC f e n i j d m z w hi hm he hn))
  let L := (1+((min j d:ℕ):ℝ))^(37/50:ℝ)
  let R := (1+((min j d / 2:ℕ):ℝ))^(7/4+digit f)
  let V := averageWeight 20 (digit f) m
  have hl : 0 < L := by unfold L; positivity
  have hr : 0 < R := by unfold R; positivity
  calc
    _ = (((pre f e n m z).card:ℝ)*tilt f m*Soft.sliceFactor m)*
        (D*C*axis m d*axis m j*L/R) := by unfold L R; ring
    _ ≤ (m:ℝ)^2*V*(D*C*axis m d*axis m j*L/R) :=
      mul_le_mul_of_nonneg_right (pre_factor f e n m z hm' hz he hn) (by positivity)
    _ = D*C*V*((m:ℝ)^2*axis m d*axis m j*L/R) := by ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left (axis_ratio i j d m f hi hm)
        (show 0 ≤ D*C*V from mul_nonneg (by positivity) ha)).trans
      exact le_of_eq (by unfold V; ring)

theorem small_tail (C : ℝ) (hC : 0<C) (f : Bool) (ε : ℝ) (hε : 0<ε) :
    ∃ M : ℕ, ∀ X : ℕ, 1 ≤ X → ((anisoTail (degrees C f) X M).card:ℝ) ≤ ε*X := by
  obtain ⟨D,hD,h⟩ := compressed
  have hl : 0 < loss := by unfold loss; positivity
  apply aniso_counting (by positivity : 0 ≤ 64*C*loss) (by positivity : 0 < 4*D*C)
    (orientation_bound hC f) _ ε hε
  intro i j d hi
  refine ⟨digit f,slices C f j d,digit_cases f,cover hC hi,?_⟩
  intro m hm
  let V := D*C*(2:ℝ)^(j+d)*averageWeight 20 (digit f) m/
          (1+((min j d:ℕ):ℝ))^(7/4+digit f-37/50)
  have ha := averageWeight_nonneg f m
  have hv : 0 ≤ V := by unfold V; positivity
  unfold slices
  apply le_trans (uniform_union _ _ ((m:ℝ)*V) ?_)
  · rw [show signs.card=4 by decide,Nat.cast_ofNat]
    exact le_of_eq (by unfold V; ring)
  intro σ hσ
  simp only [signs,mem_product,mem_insert,mem_singleton] at hσ
  apply le_trans (uniform_union _ _ V (fun z hz => h C hC f _ _ i j d m z hi hm hz hσ.1 hσ.2))
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count_initial _ _)) hv

end
end MooreDensity.DetBox.Wide

