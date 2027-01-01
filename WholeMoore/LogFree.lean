module

public import LogRecovery
public import LogEven
public import LogBoxes
public import LogLimit

/-!
# Removing the logarithmic loss from the near-top degree count
-/

@[expose] public section
namespace MooreDensity.DetBox
noncomputable section


open Finset Filter
open scoped Classical Topology

theorem side_size_bound {a b w i l : ℕ} (h : a ≤ (w+1)*b)
    (hb : b < 2^(i+1)) (hw : w < 2^(l+1)) : a < sideLength i l := by
  apply h.trans_lt
  calc
    _ ≤ 2^(l+1)*b := Nat.mul_le_mul_right _ (by omega)
    _ < 2^(l+1)*2^(i+1) := Nat.mul_lt_mul_of_pos_left hb (by positivity)
    _ = sideLength i l := by rw [← pow_add,show l+1+(i+1)=i+l+2 by omega]; rfl

theorem row_size_bound {a b i j : ℕ} (hi : i ≤ j) (ha : 2^i ≤ a) (hb : b < 2^(j+1)) :
    b/a < rowLength i j := by
  apply (Nat.div_lt_iff_lt_mul ((by positivity : 0 < (2:ℕ)^i).trans_le ha)).mpr
  apply hb.trans_le
  apply le_trans _ (Nat.mul_le_mul_left _ ha)
  rw [rowLength,← pow_add,show j-i+1+i=j+1 by omega]

theorem targets_cover {X T k : ℕ} (h : k ∈ shortGaps X T \ evenGaps X T) :
    ∃ f i j l, i≤j ∧ i+j+2*l ≤ Nat.log 2 X ∧ T<2^(l+1) ∧ k ∈ targets f i j l := by
  obtain ⟨h,he⟩ := mem_sdiff.mp h
  have hk := (mem_Icc.mp (mem_filter.mp h).1).2
  obtain ⟨a,m,ha,ha',hm,h₁,h₂,h₃,_,h₄⟩ := gap_with_tests h
  have ho : Odd a ∧ Odd (k*(k-1)/a+1) := by
    rw [← Nat.not_even_iff_odd,← Nat.not_even_iff_odd,← not_or]
    exact fun hb => he (mem_filter.mpr ⟨h,a,h₃,hb⟩)
  obtain ⟨u,y,v,x,w,G,ht,hU,hy,hx⟩ :=
    gap_grid k a m X T hk ha ha' hm h₁ h₂ ho.1 ho.2 h₄
  obtain ⟨hu,_,hv,_⟩ := G.pos
  let i := Nat.log 2 u
  let j := Nat.log 2 v
  let l := Nat.log 2 w
  have hu₁ : 2^i ≤ u := Nat.pow_log_le_self _ hu.ne'
  have hv₁ : 2^j ≤ v := Nat.pow_log_le_self _ hv.ne'
  have hw₁ : 2^l ≤ w := Nat.pow_log_le_self _ (by omega : w ≠ 0)
  have hu₂ : u < 2^(i+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hv₂ : v < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hw₂ : w < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hlog : i+j+2*l ≤ Nat.log 2 X := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_add,pow_add,mul_comm 2 l,pow_mul]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hu₁ hv₁) (Nat.pow_le_pow_left hw₁ 2)).trans hU
  rcases le_total i j with hij|hji
  · exact ⟨false,i,j,l,hij,hlog,ht.trans hw₂,
      records_target false i j l G hu₂ (side_size_bound hy.le hu₂ hw₂)
        (row_size_bound hij hu₁ hv₂)⟩
  · exact ⟨true,j,i,l,hji,by rwa [add_comm j i],ht.trans hw₂,
      records_target true j i l G hv₂ (side_size_bound hx hv₂ hw₂)
        (row_size_bound hji hv₁ hu₂)⟩

/-- The two-level bound from shortGaps improves to order X/(T+1) uniformly. -/
theorem frequency :
    ∃ C : ℝ, 0 < C ∧ ∀ X T : ℕ, 0 < X →
      ((shortGaps X T).card:ℝ) ≤ C*X/((T:ℝ)+1) := by
  obtain ⟨C,hC,h⟩ := targets_bound
  have := logConstant_nonneg
  refine ⟨2*logConstant*C+13,by positivity,?_⟩
  intro X T hX
  have hb := log_cover X T hX (shortGaps X T \ evenGaps X T) targets C hC
    (fun _ hk => targets_cover hk) (fun f i j l hij _ _ => h f i j l hij)
  have hc : shortGaps X T ⊆ (shortGaps X T \ evenGaps X T) ∪ evenGaps X T := by
    intro k hk
    by_cases he : k ∈ evenGaps X T
    · exact mem_union_right _ he
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hk,he⟩)
  apply le_trans (Nat.cast_le.mpr ((card_le_card hc).trans (card_union_le _ _)))
  rw [Nat.cast_add,add_mul _ 13,add_div]
  exact add_le_add hb (even_gap_bound X T)

/-- Arbitrarily slow divergence is enough. No monotonicity assumption. -/
theorem own_gap {T : ℕ → ℕ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun X : ℕ => ((ownGaps X T).card:ℝ)/X) atTop (𝓝 0) := by
  obtain ⟨_,_,h⟩ := frequency
  exact log_own_density h hT

theorem varying_gap {T : ℕ → ℕ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun X : ℕ => ((shortGaps X (T X)).card:ℝ)/X) atTop (𝓝 0) := by
  obtain ⟨_,_,h⟩ := frequency
  exact log_density h hT

end
end MooreDensity.DetBox

