module

public import WidePass
import all SoftNumbers

/-!
# The three-dimensional weighted count and the summable exponent
-/

@[expose] public section
namespace MooreDensity.DetBox.Wide
noncomputable section


open Finset
open scoped Classical

def bad (l f : Bool) (e n : ℤ) := badIndicator l f e n (seedA f) (seedB f)

lemma bad_triple (l f : Bool) (m : ℕ) {e n : ℤ} (he : e=1 ∨ e= -1) (hn : n=1 ∨ n= -1) :
    Soft.Triple (smallP m) (rate e n) (bad l f e n) := by
  have H (p : ℕ) (hp : p ∈ smallP m) := (small_mem.mp hp).2
  refine ⟨fun p hp => (H p hp).1,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨h₀,h₁,_⟩ := (shape he hn).bound p (H p hp).1 (H p hp).2
    exact ⟨h₀,h₁⟩
  · exact fun p hp r s t => bad_bit l f _ _ _ _ r s t p (H p hp).1
  · exact fun p hp r s t t' => bad_period l f _ _ _ _ r s t t' p (H p hp).1
  · exact fun p hp r s r' s' => bad_invariant l f _ _ _ _ r s r' s' p (H p hp).1
  · intro p hp
    exact bad_mean l f e n (seedA f) (seedB f) p (H p hp).1


def pts (C : ℝ) (m U V W : ℕ) (B : ℕ → ℕ → ℕ → ℕ → ℝ) :=
  (range U ×ˢ range V ×ˢ range W).filter fun w =>
    1 ≤ C*(1+(m:ℝ))^(37/50:ℝ)*Soft.survive (smallP m) (B w.1 w.2.1 w.2.2)

lemma filtered_count {C : ℝ} (hC : 0<C) (m U V W : ℕ) {B : ℕ → ℕ → ℕ → ℕ → ℝ}
    {g : ℕ → ℝ} (h : Soft.Triple (smallP m) g B) :
    ((pts C m U V W B).card:ℝ) ≤
      C*(1+(m:ℝ))^(37/50:ℝ)*(∑ u ∈ range U,∑ v ∈ range V, ∑ w ∈ range W,
        Soft.survive (smallP m) (B u v w)) := by
  let S := range U ×ˢ range V ×ˢ range W
  let F (w : ℕ × ℕ × ℕ) := C*(1+(m:ℝ))^(37/50:ℝ)*Soft.survive (smallP m) (B w.1 w.2.1 w.2.2)
  calc
    _ = ∑ _w ∈ pts C m U V W B, (1:ℝ) := by simp
    _ ≤ ∑ w ∈ pts C m U V W B, F w := sum_le_sum fun _ hw => (mem_filter.mp hw).2
    _ ≤ ∑ w ∈ S, F w := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro w _ _
      exact mul_nonneg (by positivity) (prod_nonneg fun p hp =>
        sub_nonneg.mpr (h.bit p hp _ _ _).2)
    _ = _ := by simp only [S,F,sum_product,←mul_sum]

def loss : ℝ := ((2:ℝ)^51+6) * (24000:ℝ)^(11/4:ℝ)

theorem pts_limit {C : ℝ} (hC : 0<C) (l f : Bool) (m U V W : ℕ)
    (hu : 2^m ≤ U) (hv : 2^m ≤ V) (hw : 2^m ≤ W)
    {e n : ℤ} (he : e=1 ∨ e= -1) (hn : n=1 ∨ n= -1) :
    ((pts C m U V W (bad l f e n)).card:ℝ) ≤
      C*loss*(U:ℝ)*V*W/(1+(m:ℝ))^(201/100:ℝ) := by
  have h := bad_triple l f m he hn
  have hd : 1 ≤ level m := Nat.one_le_pow _ _ (by decide)
  apply (filtered_count hC m U V W h).trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (h.bound_sift hd (by positivity) hu hv hw) (by positivity))
  rw [Nat.cast_pow,Nat.cast_ofNat]
  have hnum := Soft.log_inverse_mass (shape he hn) m
  have hn' : 1 / weightMass (smallP m) (rate e n) (level m) + 6*(level m:ℝ)^6/2^m ≤
      loss/(1+(m:ℝ))^(11/4:ℝ) := by
    unfold loss
    rw [mul_div_assoc] at hnum
    rw [mul_div_assoc,mul_div_assoc]
    linarith [Soft.log_error m]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn'
    (by positivity)) (by positivity))
  rw [show (11/4:ℝ)=37/50+201/100 by norm_num,Real.rpow_add (by positivity)]
  exact le_of_eq (by field_simp)

end
end MooreDensity.DetBox.Wide

