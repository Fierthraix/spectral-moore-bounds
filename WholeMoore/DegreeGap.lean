module

public import JumpBounds

/-!
# Counting degrees with a small nonzero deficit from the universal bound
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open SharpMoore.General MooreGeometry Finset
open scoped Classical

/-- Degrees whose actual maximum has a small, strictly positive deficit. -/
def shortGaps (X T : ℕ) : Finset ℕ :=
  (Icc 17 X).filter fun k => ∃ n, IsGreatest (sortedOrders k (Real.sqrt k)) n ∧
    n < 2*k^2 ∧ (T+2)*(2*k^2-n) ≤ 2*k

/-- For fixed factors u,v of m, the defect h is unique in its block of length m.
It is 0 modulo u and 1 modulo v. -/
theorem split_unique {h j w u v : ℕ} (hm : 0 < u*v)
    (hh : 2 ≤ h) (hj : 2 ≤ j) (hu : u ∣ h) (hv : v ∣ h-1)
    (hu' : u ∣ j) (hv' : v ∣ j-1)
    (hw : (h-1)/(u*v)=w) (hw' : (j-1)/(u*v)=w) :
    h = j := by
  have hco := Nat.Coprime.of_dvd hu hv
    ((Nat.coprime_self_sub_right (by omega : 1 ≤ h)).mpr (Nat.coprime_one_right _))
  have h₁ := Nat.div_mul_le_self (h-1) (u*v)
  have h₂ := Nat.div_mul_le_self (j-1) (u*v)
  have h₃ := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self ((h-1)/(u*v)))
  have h₄ := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self ((j-1)/(u*v)))
  rw [hw] at h₁ h₃
  rw [hw'] at h₂ h₄
  rw [Nat.succ_mul] at h₃ h₄
  rcases lt_trichotomy h j with hlt|he|hgt
  · have hd := hco.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hu' hu)
      (show v ∣ j-h by rw [show j-h = j-1-(h-1) by omega]; exact Nat.dvd_sub hv' hv)
    have := Nat.le_of_dvd (by omega : 0 < j-h) hd
    omega
  · exact he
  · have hd := hco.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hu hu')
      (show v ∣ h-j by rw [show h-j = h-1-(j-1) by omega]; exact Nat.dvd_sub hv hv')
    have := Nat.le_of_dvd (by omega : 0 < h-j) hd
    omega

/-- The factors of m and the interval index for the defect determine the degree. -/
def records (w u v k : ℕ) : Prop :=
  ∃ a h : ℕ, 2 ≤ h ∧ k = a+h ∧ h*(h-1) = a*(u*v) ∧ u ∣ h ∧
    v ∣ h-1 ∧ (h-1)/(u*v)=w

theorem records_unique {w u v k l : ℕ} (hm : 0 < u*v) (hk : records w u v k)
    (hl : records w u v l) : k=l := by
  obtain ⟨a,h,hh,rfl,h₁,h₂,h₃,h₄⟩ := hk
  obtain ⟨b,j,hj,rfl,h₅,h₆,h₇,h₈⟩ := hl
  have := split_unique hm hh hj h₂ h₃ h₆ h₇ h₄ h₈
  subst j
  rw [Nat.eq_of_mul_eq_mul_right hm (h₁.symm.trans h₅)]

theorem gap_parameters {X T k : ℕ} (h : k ∈ shortGaps X T) :
    ∃ a h m : ℕ, 2 ≤ h ∧ k = a+h ∧ 2 ≤ m ∧ h*(h-1) = a*m ∧ (T+1)*h ≤ a := by
  obtain ⟨hi,n,hm,hn,ht⟩ := mem_filter.mp h
  have hk := (mem_Icc.mp hi).1
  have ht' : 2*(2*k^2-n) ≤ 2*k := by
    have := Nat.mul_le_mul_right (2*k^2-n) (show 2 ≤ T+2 by omega)
    omega
  have hn' : 2*(k*(k-1)) < n := by
    have he : k*(k-1)+k = k^2 := by rw [← mul_add_one,Nat.sub_add_cancel (by omega),sq]
    omega
  have hnp : ¬ AffineBlocks k := fun hp => hn.ne (hm.unique ((sorted_top hk).mpr hp))
  rw [sorted_eq (by omega)] at hm
  obtain ⟨a,m,ha,ha',he,hmp,hme⟩ := gap_parameter hk hn' hm.1 hnp
  refine ⟨a,k-a,m,by omega,by omega,hmp,hme,?_⟩
  have hi : k*(k-1)+k=k^2 := by rw [← mul_add_one,Nat.sub_add_cancel (by omega),sq]
  rw [show 2*k^2-n = 2*(k-a) by omega] at ht
  nlinarith [show k = a+(k-a) by omega]

theorem gap_record {X T k : ℕ} (h : k ∈ shortGaps X T) :
    ∃ w ∈ Ioc T X, ∃ u ∈ Icc 1 X, ∃ v ∈ Icc 1 (X/(w^2*u)), records w u v k := by
  have hx := (mem_Icc.mp (mem_filter.mp h).1).2
  obtain ⟨a,j,m,hj,hk,hm,he,ht⟩ := gap_parameters h
  have hp : 0 < m := by omega
  let w := (j-1)/m
  have hw : T+1 ≤ w := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    apply le_of_mul_le_mul_left _ (show 0 < j by omega)
    calc
      j*((T+1)*m) = (T+1)*j*m := by ring
      _ ≤ a*m := Nat.mul_le_mul_right m ht
      _ = j*(j-1) := he.symm
  have ht₁ : w*m ≤ j-1 := Nat.div_mul_le_self _ _
  have ht₂ : w^2*m ≤ X := by
    apply le_trans _ (show a ≤ X by omega)
    apply le_of_mul_le_mul_right _ hp
    rw [← he,show w^2*m*m = w*m*(w*m) by ring]
    exact Nat.mul_le_mul (by omega) ht₁
  obtain ⟨u,v,h₁,h₂,h₃⟩ := Nat.dvd_mul.mp (show m ∣ j*(j-1) by rw [he]; exact dvd_mul_left _ _)
  have hu : 0 < u := Nat.pos_of_dvd_of_pos h₁ (by omega)
  have hv : 0 < v := Nat.pos_of_dvd_of_pos h₂ (by omega)
  have hw₀ : 0 < w := by omega
  have hw₁ := Nat.le_mul_of_pos_right w hp
  refine ⟨w,mem_Ioc.mpr ⟨by omega,by omega⟩,u,mem_Icc.mpr ⟨hu,?_⟩,v,
    mem_Icc.mpr ⟨hv,?_⟩,a,j,hj,hk,by rw [h₃,he],h₁,h₂,by rw [h₃]⟩
  · exact (Nat.le_of_dvd (by omega) h₁).trans (by omega)
  · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [mul_comm, mul_assoc,h₃]
    exact ht₂

end
end MooreDensity

