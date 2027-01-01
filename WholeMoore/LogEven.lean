module

public import DegreeGap
public import GeneralObstruction
public import Paired
public import LogDivisors

/-!
# Even parameters in the short-gap problem

The rational determinants force either the degree or the half-deficit
to be a square. For a square half-deficit j² the possible class sizes
divide j²(j²−1), giving at most 12j possibilities.
-/

@[expose] public section
noncomputable section
namespace MooreDensity

open SharpMoore.General MooreGeometry Finset
open scoped Classical

def evenGaps (X T : ℕ) :=
  (shortGaps X T).filter fun k => ∃ a : ℕ,
    IsGreatest (sortedOrders k (Real.sqrt k)) (2*(k*(k-1)+a)) ∧
    (Even a ∨ Even (k*(k-1)/a+1))

theorem gap_with_tests {X T k : ℕ} (h : k ∈ shortGaps X T) :
    ∃ a m : ℕ, 1 < a ∧ a < k-1 ∧ 2 ≤ m ∧ (k-a)*(k-a-1) = a*m ∧
      (T+2)*(k-a) ≤ k ∧ IsGreatest (sortedOrders k (Real.sqrt k)) (2*(k*(k-1)+a)) ∧
      a ∣ k*(k-1) ∧ Tests k a (k*(k-1)/a+1) := by
  obtain ⟨hi,n,hm,hn,ht⟩ := mem_filter.mp h
  have hk := (mem_Icc.mp hi).1
  have hk' : k*(k-1)+k=k^2 := by rw [← mul_add_one,Nat.sub_add_cancel (by omega),sq]
  have h₁ : 2*(2*k^2-n) ≤ 2*k :=
    (Nat.mul_le_mul_right _ (show 2 ≤ T+2 by omega)).trans ht
  have hn' : 2*(k*(k-1)) < n := by omega
  have hnp : ¬AffineBlocks k := fun hp => hn.ne (hm.unique ((sorted_top hk).mpr hp))
  have hg := hm.1
  rw [sorted_eq (by omega)] at hg
  obtain ⟨a,m,ha,ha',he,hmp,hme⟩ := gap_parameter hk hn' hg hnp
  have ht' : (T+2)*(k-a) ≤ k := by
    rw [show 2*k^2-n = 2*(k-a) by omega, mul_left_comm] at ht
    omega
  refine ⟨a,m,by omega,ha',hmp,hme,ht',he ▸ hm,?_⟩
  obtain ⟨V,hv,G,hg',hc,hr,hs,rfl⟩ := hg
  have := hc.nonempty
  obtain ⟨b,_,_,hd,hb,D⟩ := near_tests G (by omega) (.inr hk) hr hs hn'
  rw [show a = b by omega]
  exact ⟨hd,D⟩

private theorem even_square {k a b : ℕ} (ha : 1 < a) (h : a < k)
    (hb : b = k*(k-1)/a+1) (he : Even a ∨ Even b) (D : Tests k a b) :
    IsSquare k ∨ IsSquare (k-a) := by
  have hb' : 0 < b := hb.symm ▸ Nat.succ_pos _
  by_cases ho : Odd (b-1)
  · exact Or.inr (odd_quotient h ho D)
  left
  have ha' := Nat.even_iff.mp (he.resolve_right (fun e => by
    have := Nat.even_iff.mp e
    exact ho (Nat.odd_iff.mpr (by omega))))
  have h₀ : (k*(k-1))%2 = 0 := by
    rw [Nat.mul_mod]
    rcases Nat.mod_two_eq_zero_or_one k with h₁|h₁
    · rw [h₁, zero_mul]; rfl
    · rw [show (k-1)%2 = 0 by omega, mul_zero]; rfl
  have hle : b ≤ k*(k-1)+a := by have := Nat.div_le_self (k*(k-1)) a; omega
  have hod : Odd (k*(k-1)+a-b) := by rw [Nat.odd_iff] at ho ⊢; omega
  have hka : 0 < (k:ℚ)-a := sub_pos.mpr (by exact_mod_cast h)
  have hkp : (0:ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hi := IsSquare.of_mul_right (by positivity) D.incidence_rat D.quotient_rat
  obtain ⟨j,hj⟩ := hod
  rw [hj,pow_succ,mul_comm] at hi
  exact Rat.isSquare_natCast_iff.mp
    (IsSquare.of_mul_right (by positivity) hi ((even_two_mul j).isSquare_pow _))

private def logCandidates (H : ℕ) :=
  ((Icc 1 H).image (fun j => j^2)) ∪
    (Icc 1 H.sqrt).biUnion (fun j =>
      (j^2 * (j^2 - 1)).divisors.image fun a => a + j^2)

private theorem log_candidates_le (H : ℕ) :
    (logCandidates H).card ≤ 13 * H := by
  unfold logCandidates
  apply le_trans (card_union_le _ _)
  rw [show 13*H = H + 12*H by omega]
  apply Nat.add_le_add
  · simpa [Nat.card_Icc] using
      (card_image_le (s := Icc 1 H) (f := fun j => j^2))
  · apply le_trans card_biUnion_le
    calc
      _ ≤ ∑ _j ∈ Icc 1 H.sqrt, 12*H.sqrt := by
        refine sum_le_sum fun j hj => card_image_le.trans ((log_square_divisors j).trans ?_)
        exact Nat.mul_le_mul_left _ (mem_Icc.mp hj).2
      _ ≤ 12 * H := by
        simp only [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
        rw [Nat.mul_left_comm]
        exact Nat.mul_le_mul_left _ (Nat.sqrt_le H)

private theorem even_subset (X T : ℕ) :
    evenGaps X T ⊆ logCandidates (X/(T+2)) := by
  intro k hk
  obtain ⟨hs,b,hb,he⟩ := mem_filter.mp hk
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hs).1
  obtain ⟨a,m,ha,ha',hm,heq,ht,hg,_,D⟩ := gap_with_tests hs
  have he' := hg.unique hb
  rw [show b = a by omega] at he
  have hmax : k-a ≤ X/(T+2) := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
    exact ht.trans h₂
  rcases even_square ha (by omega) rfl he D with ⟨j,hj⟩|⟨j,hj⟩
  · have hkm : k ≤ (k-a)*(k-a) := by
      have he₁ : k-a-1+1 = k-a := by omega
      have he₂ := Nat.mul_le_mul_left a (show 1 ≤ m by omega)
      have he₃ := congrArg (fun t => (k-a)*t) he₁
      rw [Nat.mul_add, heq, Nat.mul_one] at he₃
      omega
    have hle : j ≤ k-a :=
      (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
        (by rw [sq,sq,← hj]; exact hkm)
    have hp : 0 < j := by
      by_contra! h
      rw [show j=0 by omega,zero_mul] at hj
      omega
    exact mem_union_left _ (mem_image.mpr ⟨j,mem_Icc.mpr ⟨hp,hle.trans hmax⟩,
      (sq j).trans hj.symm⟩)
  · have hp : 0 < j := by
      by_contra! h
      rw [show j=0 by omega,zero_mul] at hj
      omega
    have hle := Nat.le_sqrt.mpr (hj ▸ hmax : j*j ≤ X/(T+2))
    apply mem_union_right
    refine mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hp,hle⟩,mem_image.mpr ⟨a,?_,?_⟩⟩
    · rw [sq,← hj]
      exact Nat.mem_divisors.mpr ⟨⟨m,heq⟩,by rw [heq]; positivity⟩
    · rw [sq,← hj]
      omega

theorem even_gap_count (X T : ℕ) :
    (evenGaps X T).card ≤ 13 * (X/(T+2)) :=
  (card_le_card (even_subset X T)).trans (log_candidates_le _)

theorem even_gap_bound (X T : ℕ) :
    ((evenGaps X T).card:ℝ) ≤ 13*(X:ℝ)/((T:ℝ)+1) := by
  refine (Nat.cast_le.mpr (even_gap_count X T)).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Nat.cast_div_le.trans
  rw [Nat.cast_add,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

end MooreDensity
end
