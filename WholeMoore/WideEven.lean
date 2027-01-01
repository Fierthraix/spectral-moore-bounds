module

public import EvenSparse
import all EvenSparse
import all LogEven

/-!
# Even parameters for maxima throughout the intermediate range

No upper bound on the positive deficit is needed. The rational square
conditions put the degree into the same sparse candidate family as for
short deficits. The graph tests also cover class size one.
-/

@[expose] public section
noncomputable section
namespace MooreDensity

open SharpMoore.General MooreGeometry Finset Filter
open scoped Classical Topology

def wideEven (X : ℕ) : Finset ℕ :=
  (Icc 17 X).filter fun k => ∃ a : ℕ, 1 ≤ a ∧ a < k-1 ∧
    IsGreatest (sortedOrders k (Real.sqrt k)) (2*(k*(k-1)+a)) ∧
    (Even a ∨ Even (k*(k-1)/a+1))

theorem wide_tests {k a : ℕ} (hk : 17 ≤ k) (ha : 1 ≤ a) (_ha' : a < k-1)
    (hm : IsGreatest (sortedOrders k (Real.sqrt k)) (2*(k*(k-1)+a))) :
    a ∣ k*(k-1) ∧ Tests k a (k*(k-1)/a+1) := by
  have hg := hm.1
  rw [sorted_eq (by omega)] at hg
  obtain ⟨V,hv,G,hg',hc,hr,hs,hcard⟩ := hg
  have := hc.nonempty
  obtain ⟨b,_,_,hd,hb,D⟩ := near_tests G (by omega) (.inr hk) hr hs (by omega)
  rw [show a = b by omega]
  exact ⟨hd,D⟩

private theorem wideEven_subset (X : ℕ) : wideEven X ⊆ sparseCandidates X := by
  intro k hk
  obtain ⟨hk,a,ha,ha',hm,he⟩ := mem_filter.mp hk
  obtain ⟨hk,hX⟩ := mem_Icc.mp hk
  obtain ⟨hd,D⟩ := wide_tests hk ha ha' hm
  have hs : IsSquare k ∨ IsSquare (k-a) := by
    by_cases h : 1 < a
    · exact even_square h (by omega) rfl he D
    have hb := he.resolve_left (fun ha₀ => by have := Nat.even_iff.mp ha₀; omega)
    have aux (m : ℕ) (hm : Even (m+1)) : Odd (m+1-1) := by
      rw [Nat.odd_iff]
      rw [Nat.even_iff] at hm
      omega
    exact Or.inr (odd_quotient (by omega) (aux _ hb) D)
  rcases hs with ⟨j,hj⟩|⟨j,hj⟩
  · have hp : 0 < j := Nat.pos_of_mul_pos_left (by rw [← hj]; omega : 0 < j*j)
    have hle := Nat.le_sqrt.mpr (hj ▸ hX : j*j ≤ X)
    exact mem_union_left _ (mem_image.mpr ⟨j,mem_Icc.mpr ⟨hp,hle⟩,(sq j).trans hj.symm⟩)
  · have hp : 0 < j := Nat.pos_of_mul_pos_left (by rw [← hj]; omega : 0 < j*j)
    have hle : j ≤ X.sqrt := Nat.le_sqrt.mpr (by omega)
    have hd₁ := Nat.dvd_sub hd (dvd_mul_right a (k-1))
    rw [← Nat.sub_mul] at hd₁
    have hd₂ := Nat.dvd_sub hd₁ (dvd_mul_left a (k-a))
    rw [← Nat.mul_sub,show k-1-a = k-a-1 by omega] at hd₂
    apply mem_union_right
    refine mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨hp,hle⟩,mem_image.mpr ⟨a,?_,?_⟩⟩
    · rw [sq,← hj]
      exact Nat.mem_divisors.mpr ⟨hd₂,Nat.mul_ne_zero (by omega) (by omega)⟩
    · rw [sq,← hj]
      omega


private theorem wide_count (X : ℕ) :
    (wideEven X).card ≤ X.sqrt*(1+12^256*(X.sqrt.sqrt+1)) := by
  refine (card_le_card (wideEven_subset X)).trans ?_
  unfold sparseCandidates
  refine (card_union_le _ _).trans ?_
  rw [Nat.mul_add,Nat.mul_one]
  apply Nat.add_le_add
  · simpa [Nat.card_Icc] using
      (card_image_le (s := Icc 1 X.sqrt) (f := fun j => j^2))
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _j ∈ Icc 1 X.sqrt, 12^256*(X.sqrt.sqrt+1) := by
        refine sum_le_sum fun j hj => card_image_le.trans ((square_sparse_divisors j).trans ?_)
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.le_sqrt.mpr ((Nat.sqrt_le j).trans (mem_Icc.mp hj).2)) _)
      _ = _ := by rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]

theorem wide_even_sparse_bound (X : ℕ) (hX : 0 < X) :
    (wideEven X).card * X.sqrt.sqrt ≤ (1+2*12^256) * X := by
  let z := X.sqrt.sqrt
  have hz : 1 ≤ z := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hX)
  have he : 1+12^256*(z+1) ≤ (1+2*12^256)*z := by
    rw [Nat.add_mul,Nat.one_mul,mul_assoc]
    exact Nat.add_le_add hz (by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (show z+1 ≤ 2*z by omega))
  calc
    _ ≤ X.sqrt * (1+12^256*(z+1)) * z := Nat.mul_le_mul_right _ (wide_count X)
    _ ≤ X.sqrt * ((1+2*12^256)*z) * z :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)
    _ = (1+2*12^256) * ((z*z) * X.sqrt) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_right X.sqrt (Nat.sqrt_le _)).trans (Nat.sqrt_le _))

theorem wide_even_sparse :
    Tendsto (fun X : ℕ => ((wideEven X).card:ℝ)/X) atTop (𝓝 0) := by
  have hs : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.2
    intro k
    exact (eventually_ge_atTop (k*k)).mono fun _ h => Nat.le_sqrt.mpr h
  have ht : Tendsto (fun X : ℕ => (X.sqrt.sqrt:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hs.comp hs)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (ht.const_div_atTop ((1+2*12^256:ℕ):ℝ)) (Eventually.of_forall fun X => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  have hz := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hX)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [← Nat.cast_mul,← Nat.cast_mul]
  exact Nat.cast_le.mpr (wide_even_sparse_bound X hX)

end MooreDensity
end

