module

public import LogFree
public import TailBoxes

/-!
# Reducing short gaps to fixed rows and comparable rows

The lower limit on the ratio y/u comes from the original short gap.
A gap outside the stricter cutoff gives an upper limit directly from
the degree equation, independently of the auxiliary dyadic scale.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox

open Finset SharpMoore.General
open scoped Classical

def splitBound (M T : ℕ) := 2^(M+3)*(T+2)

private theorem ratio_bounds {k a b u y v x T : ℕ}
    (G : Grid k a b u y v x) (h₀ : 2*(k-a) ≤ k) (hT : k < (T+2)*(k-a)) :
    u ≤ y ∧ y < (T+1)*u ∧ v ≤ x ∧ x ≤ (T+1)*v := by
  obtain ⟨hu,_,hv,hx⟩ := G.pos
  have hd : k-a = x*u := by
    rw [G.degree,G.classSize,mul_add,Nat.add_sub_cancel]
  rw [hd,G.degree,mul_left_comm] at h₀ hT
  have h₁ := Nat.le_of_mul_le_mul_left h₀ hx
  have h₂ := Nat.lt_of_mul_lt_mul_left hT
  rw [Nat.succ_mul] at h₂
  have hdet := G.det
  have hy : y < (T+1)*u := by omega
  refine ⟨by omega,hy,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hu
    rw [mul_comm u v,hdet]
    exact (Nat.mul_le_mul_left v (by omega : u ≤ y)).trans (Nat.le_succ _)
  · apply Nat.le_of_mul_le_mul_left _ hu
    rw [hdet,show u*((T+1)*v)=v*((T+1)*u) by ring]
    exact Nat.mul_lt_mul_of_pos_left hy hv

private theorem scale_bounds {X M T a b i j : ℕ} (hij : i ≤ j)
    (hi : 2^i ≤ a) (hi' : a < 2^(i+1)) (hj : 2^j ≤ b) (hj' : b < 2^(j+1))
    (hX : a*b ≤ X) (hm : ¬ M ≤ min i (j-i)) :
    a ≤ 2^M ∨ a+b ≤ splitBound M T * X.sqrt := by
  by_cases h : i < M
  · exact Or.inl (hi'.le.trans (Nat.pow_le_pow_right (by decide) h))
  right
  have hs : 2^i ≤ X.sqrt := by
    apply Nat.le_sqrt.mpr
    exact (Nat.mul_le_mul hi ((Nat.pow_le_pow_right (by decide) hij).trans hj)).trans hX
  have hb : b ≤ 2^M*X.sqrt := by
    refine hj'.le.trans ?_
    rw [show 2^M*X.sqrt = X.sqrt*2^M by rw [mul_comm]]
    apply le_trans _ (Nat.mul_le_mul_right _ hs)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ha : a ≤ 2^M*X.sqrt := by
    apply hi'.le.trans
    apply le_trans _ (Nat.mul_le_mul_left _ hs)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine (Nat.add_le_add ha hb).trans ?_
  rw [← two_mul,← mul_assoc]
  apply Nat.mul_le_mul_right
  rw [mul_comm,← pow_succ]
  exact (Nat.pow_le_pow_right (by decide) (show M+1 ≤ M+3 by omega)).trans
    (Nat.le_mul_of_pos_right _ (by omega))

private theorem scale_small {r s M T : ℕ} (h : s ≤ (T+1)*r) (hr : r ≤ 2^M) :
    s ≤ splitBound M T ∧ r ≤ splitBound M T := by
  have hm := Nat.pow_le_pow_right (n := 2) (by decide) (show M ≤ M+3 by omega)
  constructor
  · rw [splitBound,mul_comm]
    exact h.trans (Nat.mul_le_mul (by omega) (hr.trans hm))
  · exact (hr.trans hm).trans (Nat.le_mul_of_pos_right _ (by omega))

/-- Splitting into the even case, a smaller positive gap, the summable tail,
or a bounded row or comparable pair of rows. -/
theorem split_gaps {X k : ℕ} (h : k ∈ shortGaps X 0) (M T : ℕ) :
    k ∈ evenGaps X 0 ∨ k ∈ shortGaps X T ∨ k ∈ tailBoxes X M ∨
    ∃ a b u y v x, Grid k a b u y v x ∧
      IsGreatest (sortedOrders k (Real.sqrt k)) (2*(k*(k-1)+a)) ∧
      ((x ≤ splitBound M T ∧ v ≤ splitBound M T) ∨
       (y ≤ splitBound M T ∧ u ≤ splitBound M T) ∨
       (u+v ≤ splitBound M T * X.sqrt ∧ u ≤ y ∧ y ≤ splitBound M T * u ∧
        v ≤ x ∧ x ≤ splitBound M T * v)) := by
  by_cases hev : k ∈ evenGaps X 0
  · exact Or.inl hev
  right
  by_cases ht : k ∈ shortGaps X T
  · exact Or.inl ht
  right
  by_cases htail : k ∈ tailBoxes X M
  · exact Or.inl htail
  right
  have hmem := (mem_filter.mp h).1
  obtain ⟨hk,hX⟩ := mem_Icc.mp hmem
  obtain ⟨a,m,ha,ha',hm,h₁,h₂,h₃,_,h₄⟩ := gap_with_tests h
  have hT : k < (T+2)*(k-a) := by
    by_contra! he
    have heq : k*(k-1)+k=k^2 := by rw [← mul_add_one,Nat.sub_add_cancel (by omega),sq]
    apply ht
    refine mem_filter.mpr ⟨hmem,_,h₃,by omega,?_⟩
    rw [show 2*k^2-2*(k*(k-1)+a)=2*(k-a) by omega,mul_left_comm]
    omega
  have ho : Odd a ∧ Odd (k*(k-1)/a+1) := by
    rw [← Nat.not_even_iff_odd,← Nat.not_even_iff_odd,← not_or]
    exact fun hb => hev (mem_filter.mpr ⟨h,a,h₃,hb⟩)
  obtain ⟨u,y,v,x,w,G,htw,hU,hy,hx⟩ :=
    gap_grid k a m X 0 hX ha ha' hm h₁ h₂ ho.1 ho.2 h₄
  refine ⟨a,_,u,y,v,x,G,h₃,?_⟩
  obtain ⟨hu,_,hv,_⟩ := G.pos
  obtain ⟨huy,hyu,hvx,hxv⟩ := ratio_bounds G h₂ hT
  have hb : T+1 ≤ splitBound M T := by
    unfold splitBound
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hy' := hyu.le.trans (Nat.mul_le_mul_right u hb)
  have hx' := hxv.trans (Nat.mul_le_mul_right v hb)
  let i := Nat.log 2 u
  let j := Nat.log 2 v
  let l := Nat.log 2 w
  have hu₁ : 2^i ≤ u := Nat.pow_log_le_self _ hu.ne'
  have hv₁ : 2^j ≤ v := Nat.pow_log_le_self _ hv.ne'
  have hw₁ : 2^l ≤ w := Nat.pow_log_le_self _ htw.ne'
  have hu₂ : u < 2^(i+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hv₂ : v < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hw₂ : w < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hlog : i+j+2*l ≤ Nat.log 2 X := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_add,pow_add,mul_comm 2 l,pow_mul]
    exact (Nat.mul_le_mul (Nat.mul_le_mul hu₁ hv₁) (Nat.pow_le_pow_left hw₁ 2)).trans hU
  have huv : u*v ≤ X := (Nat.le_mul_of_pos_right _ (pow_pos htw _)).trans hU
  rcases le_total i j with hij|hji
  · have hsmall : ¬ M ≤ min i (j-i) := by
      intro he
      apply htail
      exact mem_tailBoxes.mpr ⟨false,i,j,l,hij,hlog,he,records_target false i j l G hu₂
        (side_size_bound hy.le hu₂ hw₂) (row_size_bound hij hu₁ hv₂)⟩
    rcases scale_bounds (T := T) hij hu₁ hu₂ hv₁ hv₂ huv hsmall with h'|h'
    · exact Or.inr (Or.inl (scale_small hyu.le h'))
    · exact Or.inr (Or.inr ⟨h',huy,hy',hvx,hx'⟩)
  · have hsmall : ¬ M ≤ min j (i-j) := by
      intro he
      apply htail
      exact mem_tailBoxes.mpr ⟨true,j,i,l,hji,by rwa [add_comm j i],he,
        records_target true j i l G hv₂ (side_size_bound hx hv₂ hw₂)
          (row_size_bound hji hv₁ hu₂)⟩
    rw [mul_comm] at huv
    rcases scale_bounds (T := T) hji hv₁ hv₂ hu₁ hu₂ huv hsmall with h'|h'
    · exact Or.inl (scale_small hxv h')
    · exact Or.inr (Or.inr ⟨by rwa [add_comm u v],huy,hy',hvx,hx'⟩)

end MooreDensity.DetBox
end
