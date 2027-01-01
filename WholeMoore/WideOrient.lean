module

public import WideRecover

/-!
# Choosing the longer free row or column parameter
-/

@[expose] public section
namespace MooreDensity.DetBox.Wide
noncomputable section


open Finset
open scoped Classical

variable {k a b u y v x i j d : ℕ} {f : Bool}

theorem Scale.in_pool {C : ℝ} (hC : 0 < C) (H : Scale f i j d u y v x)
    (G : Grid k a b u y v x) (ho : ordinary C k) :
    k ∈ pool C (decide (j ≤ d)) (if j ≤ d then false else f) (min i (max j d))
      (if j ≤ d ∧ f then 2^(i+min j d+2) else 2^(i+1))
      (if j ≤ d ∧ f then 2^(i+1) else 2^(i+min j d+2)) (2^(max j d+1)) := by
  obtain ⟨hu,hy,hv,hx⟩ := G.pos
  have h₁ := H.small
  have h₂ := H.small'
  have h₃ := H.large'
  have h₄ := H.ratio'
  have h₅ := H.other
  have hq : bg f x y / sm f x y < 2^(j+1) := by
    apply (Nat.div_lt_iff_lt_mul ((by positivity : 0 < (2:ℕ)^i).trans_le h₁)).mpr
    exact h₃.trans_le (le_trans (le_of_eq (by rw [←pow_add,show j+1+i=i+j+1 by omega]))
      (Nat.mul_le_mul_left _ h₁))
  by_cases hj : j ≤ d
  · simp only [hj,decide_true,min_eq_left hj,max_eq_right hj,true_and,↓reduceIte]
    have hb := h₃.trans (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : i+j+1 < i+j+2))
    cases f <;> simp only [sm,bg,Bool.false_eq_true,↓reduceIte] at h₂ hb
    · exact record hC true false _ _ _ _ (u:=x) (y:=y) (v:=v) (x:=u)
        (show Grid k a b u y v x from G) ho hx hy hv hu (by rw [mul_comm x,G.det])
        h₂ hb ((Nat.div_lt_iff_lt_mul hx).mpr h₅)
    · exact record hC true false _ _ _ _ (u:=x) (y:=y) (v:=v) (x:=u)
        (show Grid k a b u y v x from G) ho hx hy hv hu (by rw [mul_comm x,G.det])
        hb h₂ ((Nat.div_lt_iff_lt_mul hx).mpr h₅)
  · have hh : d ≤ j := by omega
    simp only [hj,decide_false,min_eq_right hh,max_eq_left hh,false_and,↓reduceIte]
    have hb := Nat.mul_lt_mul_of_pos_left h₂ (show 0 < (2:ℕ)^(d+1) by positivity)
    rw [←pow_add,show d+1+(i+1) = i+d+2 by omega] at hb
    cases f <;> simp only [sm,bg,Bool.false_eq_true,↓reduceIte] at h₂ hb hq
    · exact record hC false false _ _ _ _ (u:=x) (y:=v) (v:=y) (x:=u)
        (show Grid k a b u y v x from G) ho hx hv hy hu (by rw [mul_comm x,G.det,mul_comm v])
        h₂ (h₅.trans hb) hq
    · exact record hC false true _ _ _ _ (u:=x) (y:=v) (v:=y) (x:=u)
        (show Grid k a b u y v x from G) ho hx hv hy hu (by rw [mul_comm x,G.det,mul_comm v])
        h₂ (h₄.trans hb) hq

theorem orientation_bound {C : ℝ} (hC : 0<C) (f : Bool) (i j d : ℕ) :
    ((degrees C f i j d).card : ℝ) ≤
      64*C*loss*(2:ℝ)^(2*i+j+d)/(1+((min i (max j d):ℕ):ℝ))^(201/100:ℝ) := by
  let m := min i (max j d)
  let U := if j ≤ d ∧ f then 2^(i+min j d+2) else 2^(i+1)
  let V := if j ≤ d ∧ f then 2^(i+1) else 2^(i+min j d+2)
  let W := 2^(max j d+1)
  have hu : 2^m ≤ U := by unfold U; split <;> apply Nat.pow_le_pow_right (by decide) <;> unfold m <;> omega
  have hv : 2^m ≤ V := by unfold V; split <;> apply Nat.pow_le_pow_right (by decide) <;> unfold m <;> omega
  have hw : 2^m ≤ W := by unfold W; apply Nat.pow_le_pow_right (by decide); unfold m; omega
  have hsub : degrees C f i j d ⊆ pool C (decide (j ≤ d)) (if j ≤ d then false else f) m U V W := by
    intro k hk
    obtain ⟨_,ho,a,b,u,y,v,x,G,H⟩ := mem_filter.mp hk
    exact H.in_pool hC G ho
  have he : (U:ℝ)*V*W=16*(2:ℝ)^(2*i+j+d) := by
    unfold U V W
    split <;> push_cast <;> rw [←pow_add,←pow_add,show (16:ℝ)=2^4 by norm_num,←pow_add] <;>
      congr 1 <;> omega
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans
  apply (pooled hC _ _ m _ _ _ hu hv hw).trans
  unfold m
  rw [mul_assoc (C*loss*U),mul_assoc (C*loss),← mul_assoc (U:ℝ),he]
  exact le_of_eq (by ring)

end
end MooreDensity.DetBox.Wide

