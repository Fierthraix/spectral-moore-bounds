module

public import LogRecovery
public import LogBoxes
import all LogBoxes
import Mathlib.Tactic.Ring

/-!
# Uniform tail of the dyadic sieve boxes

On each diagonal i+j=s we bound the two injective weight sums by tails
of the summable series with exponent 3/2. Both orientations are included.
-/

@[expose] public section

noncomputable section
namespace MooreDensity.DetBox
open Finset Filter
open scoped Topology

def tailIndices (s M : ℕ) :=
  (range (s/2+1)).filter fun i => M ≤ min i (s-i-i)

def diagonalTargets (M : ℕ) (f : Bool) (l s : ℕ) :=
  (tailIndices s M).biUnion fun i => targets f i (s-i) l

def levelTargets (X M : ℕ) (f : Bool) (l : ℕ) :=
  (range (Nat.log 2 X - 2*l+1)).biUnion (diagonalTargets M f l)

def sideTargets (X M : ℕ) (f : Bool) :=
  (Icc 0 (Nat.log 2 X / 2)).biUnion (levelTargets X M f)

/-- All orientations, all third exponents, and both transverse indices at least M. -/
def tailBoxes (X M : ℕ) : Finset ℕ :=
  univ.biUnion (sideTargets X M)

theorem mem_tailBoxes {X M k : ℕ} :
    k ∈ tailBoxes X M ↔
      ∃ f i j l, i ≤ j ∧ i+j+2*l ≤ Nat.log 2 X ∧ M ≤ min i (j-i) ∧
        k ∈ targets f i j l := by
  simp only [tailBoxes,sideTargets,levelTargets,diagonalTargets,tailIndices,
    mem_biUnion,mem_univ,true_and,mem_Icc,mem_range,mem_filter]
  constructor
  · rintro ⟨f,l,hl,s,hs,i,hi,hk⟩
    exact ⟨f,i,s-i,l,by omega,by omega,hi.2,hk⟩
  · rintro ⟨f,i,j,l,hij,hs,hM,hk⟩
    refine ⟨f,l,by omega,i+j,by omega,i,⟨by omega,?_⟩,?_⟩
    · simpa only [Nat.add_sub_cancel_left] using hM
    · simpa only [Nat.add_sub_cancel_left] using hk

private def term (n : ℕ) : ℝ := 1 / (n:ℝ) ^ (3/2:ℝ)
private def tailZeta (M : ℕ) : ℝ := ∑' n : ℕ, term (n+M)

private theorem tail_nonneg (M : ℕ) : 0 ≤ tailZeta M :=
  tsum_nonneg fun _ => by unfold term; positivity

private theorem index_tail (M : ℕ) (S : Finset ℕ) (f : ℕ → ℕ)
    (hf : Set.InjOn f ↑S) (hM : ∀ i ∈ S, M ≤ f i) :
    (∑ i ∈ S, 1 / (1 + (f i : ℝ)) ^ (3/2:ℝ)) ≤ tailZeta M := by
  let g (i : ℕ) := f i + 1 - M
  have he (i : ℕ) (hi : i ∈ S) : g i + M = f i + 1 :=
    Nat.sub_add_cancel ((hM i hi).trans (Nat.le_succ _))
  have hg : Set.InjOn g ↑S := by
    intro i hi j hj e
    have h := congrArg (· + M) e
    rw [he i hi,he j hj] at h
    exact hf hi hj (Nat.add_right_cancel h)
  have hs : Summable term := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have ht : Summable (fun n => term (n+M)) :=
    hs.comp_injective (i := fun n => n+M) (fun _ _ e => Nat.add_right_cancel e)
  have h := ht.sum_le_tsum (S.image g) (fun _ _ => by unfold term; positivity)
  rw [sum_image hg] at h
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro i hi
  rw [he i hi,term,Nat.cast_add,Nat.cast_one,add_comm (1:ℝ)]

private theorem diagonal_tail (s M : ℕ) :
    (∑ i ∈ tailIndices s M, 1 / (1+((min i (s-i-i):ℕ):ℝ)) ^ (3/2:ℝ)) ≤
      2 * tailZeta M := by
  have hin (i : ℕ) (hi : i ∈ tailIndices s M) := (mem_filter.mp hi).2
  have inj : Set.InjOn (fun i => s-i-i) (↑(tailIndices s M) : Set ℕ) := by
    intro i hi j hj e
    have hi' := mem_range.mp (mem_filter.mp hi).1
    have hj' := mem_range.mp (mem_filter.mp hj).1
    dsimp at e
    omega
  rw [two_mul]
  apply le_trans _ (add_le_add
    (index_tail M _ id (Set.injOn_id _) (fun i hi => (le_min_iff.mp (hin i hi)).1))
    (index_tail M _ _ inj (fun i hi => (le_min_iff.mp (hin i hi)).2)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  change _ ≤ 1 / (1 + (i:ℝ)) ^ (3/2:ℝ) + 1 / (1 + ((s-i-i:ℕ):ℝ)) ^ (3/2:ℝ)
  rcases le_total i (s-i-i) with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (by positivity)

variable {C : ℝ} (hC : 0 ≤ C)
    (hbox : ∀ (f : Bool) (i j l : ℕ), i ≤ j →
      ((targets f i j l).card:ℝ) ≤ C*(2:ℝ)^(i+j+l)/(1+((min i (j-i):ℕ):ℝ))^(3/2:ℝ))

include hC hbox in
private theorem diagonal_bound (M : ℕ) (f : Bool) (l s : ℕ) :
    ((diagonalTargets M f l s).card:ℝ) ≤
      (2 * tailZeta M * C) * (2:ℝ)^(s+l) := by
  unfold diagonalTargets
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ i ∈ tailIndices s M, (C*(2:ℝ)^(s+l)) *
        (1/(1+((min i (s-i-i):ℕ):ℝ))^(3/2:ℝ)) := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp (mem_filter.mp hi).1
      have he : i+(s-i)=s := by omega
      have hb := hbox f i (s-i) l (by omega)
      rw [he] at hb
      rwa [← mul_div_assoc,mul_one]
    _ ≤ C*(2:ℝ)^(s+l) * (2 * tailZeta M) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (diagonal_tail s M) (by positivity)
    _ = _ := by ring

include hC hbox in
private theorem side_bound (X M : ℕ) (hX : 0 < X) (f : Bool) :
    ((sideTargets X M f).card:ℝ) ≤ 16*tailZeta M*C*X := by
  have hz := tail_nonneg M
  unfold sideTargets
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ l ∈ Icc 0 (Nat.log 2 X / 2),
          (2 * tailZeta M * C) * (2 * (X:ℝ) * (1/2:ℝ)^l) := by
      apply sum_le_sum
      intro l hl
      have hh := (mem_Icc.mp hl).2
      unfold levelTargets
      apply le_trans (Nat.cast_le.mpr card_biUnion_le)
      rw [Nat.cast_sum]
      apply le_trans _ (mul_le_mul_of_nonneg_left (geom_top X l hX (by omega)) (by positivity))
      rw [mul_sum]
      exact sum_le_sum fun s _ => diagonal_bound hC hbox M f l s
    _ ≤ (2 * tailZeta M * C) * (2 * (X:ℝ) * (4 / ((↑(0:ℕ):ℝ)+1))) := by
      rw [← mul_sum,← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (geom_tail 0 _) (by positivity)) (by positivity)
    _ = _ := by push_cast; ring

include hC hbox in
private theorem both_bound (X M : ℕ) (hX : 0 < X) :
    ((tailBoxes X M).card:ℝ) ≤ 32*C*tailZeta M*X := by
  unfold tailBoxes
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _f : Bool, 16*tailZeta M*C*X := sum_le_sum fun f _ => side_bound hC hbox X M hX f
    _ = _ := by simp; ring

/-- The estimate is uniform in X and holds for every larger cutoff as well. -/
theorem tail_boxes_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ X : ℕ, 1 ≤ X →
      ((tailBoxes X M).card:ℝ) ≤ ε * X := by
  obtain ⟨C,hC,hbox⟩ := targets_bound
  have ht : Tendsto tailZeta atTop (𝓝 0) := tendsto_sum_nat_add term
  have hh := ht.const_mul (32*C)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hε)] with M hM
  intro X hX
  exact (both_bound hC hbox X M hX).trans (mul_le_mul_of_nonneg_right hM.le (by positivity))

theorem tail_boxes (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ X : ℕ, 1 ≤ X → ((tailBoxes X M).card:ℝ) ≤ ε * X :=
  (tail_boxes_eventually ε hε).exists

theorem tail_boxes_cover (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ X : ℕ, 1 ≤ X → ∀ S : Finset ℕ,
      (∀ k ∈ S, ∃ f i j l, i ≤ j ∧ i+j+2*l ≤ Nat.log 2 X ∧ M ≤ min i (j-i) ∧
        k ∈ targets f i j l) → (S.card:ℝ) ≤ ε * X := by
  obtain ⟨M,hM⟩ := tail_boxes ε hε
  refine ⟨M,fun X hX S hc => le_trans ?_ (hM X hX)⟩
  exact Nat.cast_le.mpr (card_le_card fun k hk => mem_tailBoxes.mpr (hc k hk))

end MooreDensity.DetBox
end
