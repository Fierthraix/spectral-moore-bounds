module

public import LogEven
import all LogEven

/-!
# Even cases have density zero

An elementary eighth-power divisor estimate yields a uniform bound
for every T. We reuse the candidate-set inclusion of LogEven and
restrict the degree squares to the true interval up to X.
-/

@[expose] public section

noncomputable section
namespace MooreDensity

open Finset Filter
open scoped Topology Classical

private def eighthCost (p : ℕ) := if p < 256 then 12^8 else 1

private theorem eighth_factor (p e : ℕ) (hp : p.Prime) :
    (e+1)^8 ≤ eighthCost p * p^e := by
  by_cases hl : 256 ≤ p
  · rw [eighthCost,ite_eq_right (not_lt.mpr hl),one_mul]
    have h : e+1 ≤ 2^e := by
      induction e with
      | zero => decide
      | succ n ih =>
        rw [pow_succ]
        omega
    exact (Nat.pow_le_pow_left h 8).trans (by
      rw [← pow_mul,mul_comm, pow_mul]
      exact Nat.pow_le_pow_left hl e)
  rw [eighthCost,ite_eq_left (lt_of_not_ge hl)]
  induction e with
  | zero => rw [pow_zero,mul_one]; decide
  | succ e ih =>
    by_cases hs : e+1 < 12
    · exact (Nat.pow_le_pow_left (show e+1+1 ≤ 12 by omega) 8).trans
        (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))
    have hh := Nat.pow_le_pow_left (show 12*(e+1+1) ≤ 13*(e+1) by omega) 8
    rw [mul_pow,mul_pow] at hh
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 12^8)
    calc
      _ ≤ 13^8 * (e+1)^8 := hh
      _ ≤ (12^8*p) * (12^8*p^e) :=
        Nat.mul_le_mul (le_trans (by decide : 13^8 ≤ 12^8*2)
          (Nat.mul_le_mul_left _ hp.two_le)) ih
      _ = _ := by rw [pow_succ p e]; ac_rfl

private theorem eighth_cost_bound (S : Finset ℕ) :
    ∏ p ∈ S, eighthCost p ≤ (12^256)^8 := by
  have he : (∏ p ∈ S ∩ range 256, eighthCost p) = ∏ p ∈ S, eighthCost p := by
    refine prod_subset inter_subset_left ?_
    intro p hp hn
    exact ite_eq_right (fun h => hn (mem_inter.mpr ⟨hp,mem_range.mpr h⟩))
  rw [← he]
  have hh : (∏ p ∈ S ∩ range 256, eighthCost p) = (12^8)^(S ∩ range 256).card := by
    rw [← prod_const]
    exact prod_congr rfl fun p hp => ite_eq_left (mem_range.mp (mem_inter.mp hp).2)
  rw [hh,← pow_mul,← pow_mul,mul_comm 256]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ ((card_le_card inter_subset_right).trans_eq (card_range _)))

theorem eighth_divisors (n : ℕ) : n.divisors.card^8 ≤ (12^256)^8*n := by
  by_cases hn : n=0
  · simp [hn]
  rw [Nat.card_divisors hn,← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (eighthCost p * p^(n.factorization p)) :=
      prod_le_prod fun p hp => eighth_factor _ _ (Nat.prime_of_mem_primeFactors hp)
    _ ≤ _ := by
      rw [prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn]
      exact Nat.mul_le_mul_right _ (eighth_cost_bound _)

theorem square_sparse_divisors (j : ℕ) :
    (j^2 * (j^2-1)).divisors.card ≤ 12^256*(j.sqrt+1) := by
  rw [← Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0),mul_pow]
  refine (eighth_divisors _).trans (Nat.mul_le_mul_left _ ?_)
  have hh : j ≤ (j.sqrt+1)^2 := by rw [sq]; exact (Nat.lt_succ_sqrt _).le
  calc
    _ ≤ j^2*j^2 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = j^4 := by rw [← pow_add]
    _ ≤ ((j.sqrt+1)^2)^4 := Nat.pow_le_pow_left hh _
    _ = _ := by rw [← pow_mul]

private def sparseCandidates (X : ℕ) :=
  ((Icc 1 X.sqrt).image (fun j => j^2)) ∪
    (Icc 1 X.sqrt).biUnion (fun j =>
      (j^2 * (j^2 - 1)).divisors.image fun a => a + j^2)

private theorem sparse_subset (X T : ℕ) : evenGaps X T ⊆ sparseCandidates X := by
  intro k hk
  have hX := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hk).1).1).2
  rcases mem_union.mp (even_subset X T hk) with hs|hs
  · obtain ⟨j,hj,he⟩ := mem_image.mp hs
    exact mem_union_left _ (mem_image.mpr
      ⟨j,mem_Icc.mpr ⟨(mem_Icc.mp hj).1,Nat.le_sqrt'.mpr (he.trans_le hX)⟩,he⟩)
  · obtain ⟨j,hj,ha⟩ := mem_biUnion.mp hs
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨j,mem_Icc.mpr ⟨(mem_Icc.mp hj).1,
        Nat.le_sqrt.mpr ((Nat.le_sqrt.mp (mem_Icc.mp hj).2).trans (Nat.div_le_self _ _))⟩,ha⟩)

private theorem sparse_bound (X T : ℕ) :
    (evenGaps X T).card ≤ X.sqrt*(1+12^256*(X.sqrt.sqrt+1)) := by
  refine (card_le_card (sparse_subset X T)).trans ?_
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

theorem even_sparse_bound (X T : ℕ) (hX : 0 < X) :
    (evenGaps X T).card * X.sqrt.sqrt ≤ (1+2*12^256) * X := by
  let z := X.sqrt.sqrt
  have hz : 1 ≤ z := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hX)
  have he : 1+12^256*(z+1) ≤ (1+2*12^256)*z := by
    rw [Nat.add_mul,Nat.one_mul,mul_assoc]
    exact Nat.add_le_add hz (by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left _ (show z+1 ≤ 2*z by omega))
  calc
    _ ≤ X.sqrt * (1+12^256*(z+1)) * z := Nat.mul_le_mul_right _ (sparse_bound X T)
    _ ≤ X.sqrt * ((1+2*12^256)*z) * z :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)
    _ = (1+2*12^256) * ((z*z) * X.sqrt) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_right X.sqrt (Nat.sqrt_le _)).trans (Nat.sqrt_le _))

theorem even_sparse (T : ℕ) :
    Tendsto (fun X : ℕ => ((evenGaps X T).card:ℝ)/X) atTop (𝓝 0) := by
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
  exact Nat.cast_le.mpr (even_sparse_bound X T hX)

end MooreDensity
end
