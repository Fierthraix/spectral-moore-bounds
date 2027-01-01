module

public import SplitGaps
import all SplitGaps

/-!
# Extending the split to every fixed positive class-size proportion

Assume k ≤ F a and a ≤ k−a. The ratio y/u can drop below one.
The grid is still covered by the third-index-zero boxes at scale F X.
This argument allows m=1 and a=1.
-/

@[expose] public section
noncomputable section

namespace MooreDensity.DetBox
open Finset SharpMoore.General
open scoped Classical

def wideBound (M F : ℕ) := splitBound M (4*F)

private theorem wide_sqrt (M F X : ℕ) (hX : 1 ≤ X) :
    splitBound M 0 * (F*X).sqrt ≤ wideBound M F * X.sqrt := by
  have hs : (F*X).sqrt ≤ (2*F)*X.sqrt := by
    have hz : 1 ≤ X.sqrt := Nat.sqrt_pos.mpr hX
    have h₁ : X ≤ (2*X.sqrt)^2 := by
      refine (Nat.lt_succ_sqrt X).le.trans ?_
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    have he : F*X ≤ ((2*F)*X.sqrt)^2 := by
      rw [show 2*F*X.sqrt = F*(2*X.sqrt) by ring,mul_pow]
      exact Nat.mul_le_mul (Nat.le_pow (by decide)) h₁
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    exact (Nat.le_sqrt'.mp le_rfl).trans he
  refine (Nat.mul_le_mul_left (splitBound M 0) hs).trans ?_
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  unfold wideBound splitBound
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem wide_grid {k a : ℕ} (ha : 1 ≤ a) (ha' : a < k-1)
    (hd : a ∣ k*(k-1)) (hoa : Odd a) (hob : Odd (k*(k-1)/a+1))
    (hs : Tests k a (k*(k-1)/a+1)) :
    ∃ u y v x, Grid k a (k*(k-1)/a+1) u y v x := by
  let h := k-a
  have hh : 2 ≤ h := by unfold h; omega
  have hka : k = a+h := by unfold h; omega
  have hd' : a ∣ h*(h-1) := by
    have e : k*(k-1) = h*(h-1)+a*(k+(h-1)) := by
      rw [show k-1 = a+(h-1) by omega]
      nlinarith [congrArg (fun t => t*(h-1)) hka]
    rw [e] at hd
    exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr hd
  obtain ⟨m,he⟩ := hd'
  have hp : 0 < m := Nat.pos_of_mul_pos_left (by rw [← he]; exact Nat.mul_pos (by omega) (by omega) : 0 < a*m)
  obtain ⟨u,v,h₁,h₂,h₃⟩ := Nat.dvd_mul.mp (show m ∣ h*(h-1) by rw [he]; exact dvd_mul_left _ _)
  have hu : 0 < u := Nat.pos_of_dvd_of_pos h₁ (by omega)
  have hv : 0 < v := Nat.pos_of_dvd_of_pos h₂ (by omega)
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  have hx₀ : 0 < x := Nat.pos_of_mul_pos_left (by rw [← hx]; omega : 0 < u*x)
  have hy₀ : 0 < y := Nat.pos_of_mul_pos_left (by rw [← hy]; omega : 0 < v*y)
  have hdet : u*x=v*y+1 := by omega
  have hclass : a=x*y := by
    apply mul_right_cancel₀ hp.ne'
    rw [← he,← h₃,hy,hx]
    ring
  have hdeg : k=x*(u+y) := by rw [hka,hclass,hx]; ring
  have hprev : k-1=y*(x+v) := by
    rw [show k-1=a+(h-1) by omega,hclass,hy]
    ring
  have hb : k*(k-1)/a+1=(x+v)*(u+y)+1 := by
    rw [show k*(k-1)=a*((x+v)*(u+y)) by rw [hprev,hdeg,hclass]; ring,
      Nat.mul_div_cancel_left _ ha]
  exact ⟨u,y,v,x,⟨hu,hy₀,hv,hx₀⟩,hdet,hdeg,hclass,hb,hoa,hob,hs⟩

theorem wide_ratios {k a b u y v x F X : ℕ} (G : Grid k a b u y v x)
    (hX : k ≤ X) (hlo : k ≤ F*a) (hhi : a ≤ k-a) :
    u ≤ F*y ∧ y ≤ u ∧ v ≤ F*x ∧ x ≤ v+1 ∧ u*v ≤ F*X := by
  obtain ⟨hu,hy,_,hx⟩ := G.pos
  have hdet := G.det
  have hd : k-a = x*u := by
    rw [G.degree,G.classSize,mul_add,Nat.add_sub_cancel]
  have hyu : y ≤ u := by
    rw [hd,G.classSize] at hhi
    exact Nat.le_of_mul_le_mul_left hhi hx
  have huy : u ≤ F*y := by
    rw [G.degree,G.classSize,mul_left_comm F] at hlo
    exact (Nat.le_add_right _ y).trans (Nat.le_of_mul_le_mul_left hlo hx)
  have hvx : v ≤ F*x := by
    apply Nat.le_of_mul_le_mul_right _ hy
    calc
      v*y ≤ u*x := by omega
      _ ≤ F*y*x := Nat.mul_le_mul_right _ huy
      _ = _ := by ring
  refine ⟨huy,hyu,hvx,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hu
    rw [hdet,mul_add,mul_one,mul_comm u v]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hyu) hu
  · calc
      _ ≤ u*(F*x) := Nat.mul_le_mul_left _ hvx
      _ = F*(k-a) := by rw [hd]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

def wideAlternatives (X M F u y v x : ℕ) : Prop :=
  (x ≤ wideBound M F ∧ v ≤ wideBound M F) ∨
  (y ≤ wideBound M F ∧ u ≤ wideBound M F) ∨
  (u+v ≤ wideBound M F * X.sqrt ∧ u ≤ wideBound M F*y ∧ y ≤ wideBound M F*u ∧
   v ≤ wideBound M F*x ∧ x ≤ wideBound M F*v)

theorem wide_split_grid {X F k a b u y v x : ℕ} (G : Grid k a b u y v x) (M : ℕ)
    (hF : 1 ≤ F) (hX : k ≤ X) (hlo : k ≤ F*a) (hhi : a ≤ k-a) :
    (∃ f i j, i ≤ j ∧ i+j ≤ Nat.log 2 (F*X) ∧ M ≤ min i (j-i) ∧
      k ∈ targets f i j 0) ∨ wideAlternatives X M F u y v x := by
  obtain ⟨hu,_,hv,hx⟩ := G.pos
  obtain ⟨huy,hyu,hvx,hxv,huv⟩ := wide_ratios G hX hlo hhi
  have hk : 1 ≤ X := le_trans (by rw [G.degree]; exact Nat.mul_pos hx (by omega)) hX
  have hf : 4*F+2 ≤ wideBound M F := Nat.le_mul_of_pos_left _ (by positivity)
  have hv' := hvx.trans (Nat.mul_le_mul_right x (by omega : F ≤ wideBound M F))
  have hu' := huy.trans (Nat.mul_le_mul_right y (by omega : F ≤ wideBound M F))
  have hy' := hyu.trans (Nat.le_mul_of_pos_left u (by omega : 0 < wideBound M F))
  have hx₂ : x ≤ (1+1)*v := by omega
  have hx' := hx₂.trans (Nat.mul_le_mul_right v (by omega : 1+1 ≤ wideBound M F))
  have hy₂ : y ≤ (1+1)*u := by omega
  let i := Nat.log 2 u
  let j := Nat.log 2 v
  have hi : 2^i ≤ u := Nat.pow_log_le_self _ hu.ne'
  have hj : 2^j ≤ v := Nat.pow_log_le_self _ hv.ne'
  have hi' : u < 2^(i+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hj' : v < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hlog : i+j ≤ Nat.log 2 (F*X) := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_add]
    exact (Nat.mul_le_mul hi hj).trans huv
  rcases le_total i j with hij|hji
  · by_cases hm : M ≤ min i (j-i)
    · exact Or.inl ⟨false,i,j,hij,hlog,hm,records_target false i j 0 G hi'
        (side_size_bound hy₂ hi' (by decide)) (row_size_bound hij hi hj')⟩
    right
    rcases scale_bounds (T := 0) hij hi hi' hj hj' huv hm with hs|hs
    · exact Or.inr (Or.inl (scale_small (T := 4*F) (by
        exact hyu.trans (Nat.le_mul_of_pos_left _ (by omega))) hs))
    · exact Or.inr (Or.inr ⟨hs.trans (wide_sqrt M F X hk),hu',hy',hv',hx'⟩)
  · by_cases hm : M ≤ min j (i-j)
    · exact Or.inl ⟨true,j,i,hji,by rwa [add_comm j i],hm,records_target true j i 0 G hj'
        (side_size_bound hx₂ hj' (by decide)) (row_size_bound hji hj hi')⟩
    right
    rw [mul_comm] at huv
    rcases scale_bounds (T := 0) hji hj hj' hi hi' huv hm with hs|hs
    · exact Or.inl (scale_small (T := 4*F)
        (hx₂.trans (Nat.mul_le_mul_right v (by omega))) hs)
    · rw [add_comm] at hs
      exact Or.inr (Or.inr ⟨hs.trans (wide_sqrt M F X hk),hu',hy',hv',hx'⟩)

/-- Graph version, retaining the exact maximizing order. The proof enters
the tail only with third exponent zero, as in wide_split_grid. -/
theorem wide_split {X F k a : ℕ} (M : ℕ) (hF : 1 ≤ F) (hk : 17 ≤ k) (hX : k ≤ X)
    (ha : 1 ≤ a) (ha' : a < k-1) (hlo : k ≤ F*a) (hhi : a ≤ k-a)
    (hoa : Odd a) (hob : Odd (k*(k-1)/a+1))
    (hm : IsGreatest (sortedOrders k (Real.sqrt k)) (2*(k*(k-1)+a))) :
    k ∈ tailBoxes (F*X) M ∨
    ∃ b u y v x, Grid k a b u y v x ∧
      IsGreatest (sortedOrders k (Real.sqrt k)) (2*(k*(k-1)+a)) ∧
      ((x ≤ wideBound M F ∧ v ≤ wideBound M F) ∨
       (y ≤ wideBound M F ∧ u ≤ wideBound M F) ∨
       (u+v ≤ wideBound M F * X.sqrt ∧ u ≤ wideBound M F*y ∧ y ≤ wideBound M F*u ∧
        v ≤ wideBound M F*x ∧ x ≤ wideBound M F*v)) := by
  have hg := hm.1
  rw [sorted_eq (by omega)] at hg
  obtain ⟨V,hV,G,hG,hc,hr,hs,hn⟩ := hg
  have := hc.nonempty
  obtain ⟨a',_,_,hd,he,D⟩ := near_tests G (by omega) (.inr hk) hr hs (by omega)
  have heq : a' = a := by omega
  subst a'
  obtain ⟨u,y,v,x,H⟩ := wide_grid ha ha' hd hoa hob D
  rcases wide_split_grid H M hF hX hlo hhi with ⟨f,i,j,hij,hs',hi,ht⟩|h
  · exact Or.inl (mem_tailBoxes.mpr ⟨f,i,j,0,hij,by simpa using hs',hi,ht⟩)
  · exact Or.inr ⟨_,u,y,v,x,H,hm,h⟩

end MooreDensity.DetBox
end
