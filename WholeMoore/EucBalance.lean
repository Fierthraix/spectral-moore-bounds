module

public import EucIter

/-!
# Density zero for bounded slope and comparable first coordinates
-/

@[expose] public section
namespace MooreDensity.DetBox.Euclid
noncomputable section


open Finset Filter
open scoped Classical Topology

def box (Y X : ℕ) := (Icc 1 X).filter fun k =>
  ∃ a b u y v x, Grid k a b u y v x ∧ u+v ≤ Y*X.sqrt ∧ y ≤ Y*u ∧ x ≤ Y*v

def pieces := (univ : Finset Bool) ×ˢ signs

lemma split_box {Y X k : ℕ} (h : k ∈ box Y X) :
    ∃ z ∈ pieces, Node Y 1 1 (Y*X.sqrt) [] z.1 z.2.1 z.2.2 k := by
  obtain ⟨_,a,b,u,y,v,x,h,hs,hy,hx⟩ := mem_filter.mp h
  obtain ⟨hu,hy₀,hv,hx₀⟩ := h.pos
  have hz (f : Bool) : (f,signA k a b,signB b) ∈ pieces := by
    simp only [pieces,signs,mem_product,mem_insert,mem_singleton,mem_univ,true_and]
    exact ⟨signed _,signed _⟩
  have hw : pull (works (signA k a b) (signB b) k) [] u y v x := by
    rw [pull_nil]
    exact ⟨a,b,h,rfl,rfl⟩
  rcases le_total u v with h' | h'
  · exact ⟨_,hz false,u,y,v,x,⟨hu,h',Or.inr hy₀,hy,Or.inr hx₀,hx,h.det,hw⟩,by
      simpa only [one_mul,add_comm] using hs⟩
  · exact ⟨_,hz true,v,x,u,y,⟨hv,h',Or.inr hx₀,hx,Or.inr hy₀,hy,h.det,hw⟩,by
      simpa only [one_mul] using hs⟩

theorem box_count {Y X L R : ℕ} {ε : ℝ} (hε : 0 < ε) (hL : 2 ≤ L)
    (H : Early Y ε L R) (m : ℕ) (hX : R*L^m ≤ Y*X.sqrt) :
    ((box Y X).card:ℝ) ≤ 4*(ε+2*((Y:ℝ)+1)*(1-1/(L:ℝ))^m)*Y^2*X := by
  let S (z : Bool × ℤ × ℤ) := (box Y X).filter (Node Y 1 1 (Y*X.sqrt) [] z.1 z.2.1 z.2.2)
  have hi : box Y X ⊆ pieces.biUnion S := by
    intro k hk
    obtain ⟨z,hz,hn⟩ := split_box hk
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hk,hn⟩⟩
  let A := ε+2*((Y:ℝ)+1)*(1-1/(L:ℝ))^m
  have h₀ : 0 ≤ 1-1/(L:ℝ) := sub_nonneg.mpr (div_le_self (by norm_num)
    (by exact_mod_cast (show 1 ≤ L by omega)))
  have hA : 0 ≤ A := by unfold A; positivity
  apply le_trans (Nat.cast_le.mpr ((card_le_card hi).trans card_biUnion_le))
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ pieces, A*((Y*X.sqrt:ℕ):ℝ)^2*potential 1 1 := by
      apply sum_le_sum
      intro z hz
      simp only [pieces,signs,mem_product,mem_insert,mem_singleton,mem_univ,true_and] at hz
      exact rec_bound hε hL H hz.1 hz.2 m _ _ _ _ _ _ le_rfl le_rfl
        (by simpa only [mul_one] using hX) (fun _ hk => (mem_filter.mp hk).2)
    _ = 4*A*Y^2*(X.sqrt:ℝ)^2 := by
      rw [sum_const,nsmul_eq_mul,show pieces.card=8 by decide]
      unfold potential
      push_cast
      ring
    _ ≤ _ := by
      have hs : (X.sqrt:ℝ)^2 ≤ X := by rw [sq]; exact_mod_cast Nat.sqrt_le X
      exact mul_le_mul_of_nonneg_left hs (by positivity)

theorem balanced (Y : ℕ) (hy : 1 ≤ Y) :
    Tendsto (fun X : ℕ => ((box Y X).card:ℝ)/X) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun z hz => Eventually.of_forall fun X => lt_of_lt_of_le hz (by positivity),?_⟩
  intro z hz
  let ε : ℝ := z/(16*Y^2)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨L,R,hL,H⟩ := early Y hy ε hε
  have h₀ : 0 ≤ 1-1/(L:ℝ) := sub_nonneg.mpr (div_le_self (by norm_num)
    (by exact_mod_cast (show 1 ≤ L by omega)))
  have h₁ : 1-1/(L:ℝ) < 1 := sub_lt_self _ (by positivity)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).const_mul (2*((Y:ℝ)+1))
  rw [mul_zero] at hlim
  obtain ⟨m,hm⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  filter_upwards [eventually_ge_atTop ((R*L^m)*(R*L^m)),eventually_ge_atTop 1] with X hx hx'
  have hx₁ : R*L^m ≤ Y*X.sqrt :=
    (Nat.le_sqrt.mpr hx).trans (Nat.le_mul_of_pos_left _ hy)
  rw [div_lt_iff₀ (by positivity)]
  apply lt_of_le_of_lt (box_count hε hL H m hx₁)
  apply mul_lt_mul_of_pos_right _ (by positivity)
  have he : 16*ε*(Y:ℝ)^2 = z := by unfold ε; field_simp
  change 2*((Y:ℝ)+1)*(1-1/(L:ℝ))^m < ε at hm
  nlinarith [mul_lt_mul_of_pos_right hm (show 0 < (Y:ℝ)^2 by positivity)]

end
end MooreDensity.DetBox.Euclid

