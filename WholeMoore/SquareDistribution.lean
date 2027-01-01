module

public import SharpTail
public import SquareDensity

/-!
# Distribution of the largest odd square dividing q+1

We count only q ≡ 3 modulo 4 and normalize by all primes. The
disjoint prescribed-root densities sum to one half. For each
fixed cutoff the remaining density exists and equals the exact
complement in the progression.
-/

@[expose] public section
noncomputable section
namespace MooreDensity
open Finset Filter Asymptotics Real
open scoped Classical Topology

def roots (D : Finset ℕ) (X : ℕ) : Finset ℕ :=
  D.biUnion (fun d => exactSquareSet d X)

theorem roots_density (D : Finset ℕ) (h : ∀ d ∈ D, Odd d) :
    Tendsto (fun X : ℕ => ((roots D X).card:ℝ) / X.primeCounting)
      atTop (𝓝 (∑ d ∈ D, rho d)) := by
  have hd (X : ℕ) : (↑D : Set ℕ).PairwiseDisjoint (fun d => exactSquareSet d X) := by
    intro d hd e he hne
    rw [Function.onFun,Finset.disjoint_left]
    intro q hq hq'
    exact hne (Nat.dvd_antisymm
      (exact_square_dvd hq' (h d hd) (mem_exactSquareSet.mp hq).2.2.2.1)
      (exact_square_dvd hq (h e he) (mem_exactSquareSet.mp hq').2.2.2.1))
  apply (tendsto_finsetSum (f:=fun d X => ((exactSquareSet d X).card:ℝ)/X.primeCounting)
    D (fun d hd => exact_square_density d (h d hd))).congr
  intro X
  rw [roots,card_biUnion (hd X),Nat.cast_sum,sum_div]

/-- Every prime in the progression has a largest odd square divisor of q+1. -/
theorem exists_exact_square {q X : ℕ} (h : q ∈ X.primesLE) (h4 : q%4=3) :
    ∃ d : ℕ, Odd d ∧ q ∈ exactSquareSet d X := by
  let S := (range (q+2)).filter fun d => Odd d ∧ d^2 ∣ q+1
  have hmem {d : ℕ} (hd : Odd d) (hdiv : d^2 ∣ q+1) : d ∈ S := by
    have hle := Nat.le_of_dvd (by omega : 0<q+1)
      (dvd_trans (dvd_pow_self d (by decide)) hdiv)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hd,hdiv⟩
  have hs : S.Nonempty := ⟨1,hmem odd_one (by simp)⟩
  let d := S.max' hs
  have hd : d ∈ S := S.max'_mem hs
  obtain ⟨ho,hdq⟩ := (mem_filter.mp hd).2
  refine ⟨d,ho,mem_filter.mpr ⟨h,h4,hdq,?_⟩⟩
  intro p hp hp2 hdiv
  have ht : d*p ≤ d := S.le_max' _ (hmem (ho.mul (hp.odd_of_ne_two hp2.ne')) hdiv)
  have hdpos := ho.pos
  have hlt := Nat.mul_lt_mul_of_pos_left (show 1<p by omega) hdpos
  rw [mul_one] at hlt
  exact hlt.not_ge ht

def oddThrough (Y : ℕ) := (range (Y+1)).filter Odd

def oddSquareTail (Y X : ℕ) := X.primesLE.filter fun q =>
  q%4=3 ∧ ∃ d : ℕ, Odd d ∧ Y<d ∧ d^2 ∣ q+1

def residual (Y : ℕ) := (1:ℝ)/2 - ∑ d ∈ oddThrough Y, rho d

private theorem partition_count (Y X : ℕ) :
    (oddSquareTail Y X).card + (roots (oddThrough Y) X).card =
      (X.primesLE.filter (fun q => 4 ∣ q+1)).card := by
  have hd : Disjoint (oddSquareTail Y X) (roots (oddThrough Y) X) := by
    rw [Finset.disjoint_left]
    intro q h h'
    obtain ⟨_,_,e,he,heY,heq⟩ := mem_filter.mp h
    obtain ⟨d,hd,hq⟩ := mem_biUnion.mp h'
    obtain ⟨hdY,hdo⟩ := mem_filter.mp hd
    have hle := Nat.le_of_dvd hdo.pos (exact_square_dvd hq he heq)
    have ht := mem_range.mp hdY
    omega
  rw [← card_union_of_disjoint hd]
  apply congrArg card
  ext q
  rw [mem_union,mem_filter]
  constructor
  · rintro (h|h)
    · obtain ⟨hq,h4,-⟩ := mem_filter.mp h
      exact ⟨hq,by omega⟩
    · obtain ⟨d,_,hd⟩ := mem_biUnion.mp h
      obtain ⟨hq,h4,-⟩ := mem_filter.mp hd
      exact ⟨hq,by omega⟩
  · rintro ⟨hq,hm⟩
    have h4 : q%4=3 := by omega
    obtain ⟨d,ho,hd⟩ := exists_exact_square hq h4
    rcases le_or_gt d Y with h|h
    · exact Or.inr (mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_range.mpr (by omega),ho⟩,hd⟩)
    · exact Or.inl (mem_filter.mpr ⟨hq,h4,d,ho,h,(mem_exactSquareSet.mp hd).2.2.2.1⟩)

theorem residual_density (Y : ℕ) :
    Tendsto (fun X : ℕ => ((oddSquareTail Y X).card:ℝ)/X.primeCounting)
      atTop (𝓝 (residual Y)) := by
  have h := (shifted_prime_ratio 4 (by decide)).sub
    (roots_density (oddThrough Y) (fun d hd => (mem_filter.mp hd).2))
  rw [show Nat.totient 4 = 2 by decide,Nat.cast_ofNat,← one_div] at h
  apply h.congr
  intro X
  rw [← partition_count Y X,Nat.cast_add,add_div,add_sub_cancel_right]

theorem residual_bounds (Y : ℕ) : 0 ≤ residual Y ∧ residual Y ≤ 4/((Y:ℝ)+1) := by
  have h := residual_density Y
  refine ⟨ge_of_tendsto h (Eventually.of_forall fun X => by positivity),?_⟩
  have hu : IsBoundedUnder (· ≤ ·) atTop
      (fun X : ℕ => ((squareTail X Y).card:ℝ)/X.primeCounting) := by
    refine ⟨1,eventually_map.mpr (Eventually.of_forall fun X => ?_)⟩
    apply div_le_one_of_le₀ _ (by positivity)
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Nat.cast_le.mpr (card_filter_le _ _)
  rw [← h.limsup_eq]
  apply le_trans _ (sharp_tail Y)
  apply limsup_le_limsup _ h.isBoundedUnder_ge.isCoboundedUnder_le hu
  refine Eventually.of_forall fun X => ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  obtain ⟨hq,_,d,_,hd,hdiv⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨hq,d,hd,hdiv⟩

theorem residual_tendsto : Tendsto residual atTop (𝓝 0) := by
  have hn : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun N : ℕ => (N:ℝ))
      (fun N => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x:=(4:ℝ))).div_atTop hn)
  · exact fun Y => (residual_bounds Y).1
  · exact fun Y => (residual_bounds Y).2

/-- Total arithmetic mass in the progression, relative to all primes. -/
theorem rho_total : HasSum (fun d => if Odd d then rho d else 0) ((1:ℝ)/2) := by
  have hn (d : ℕ) : 0 ≤ if Odd d then rho d else 0 := by
    split
    next h => exact ge_of_tendsto (exact_square_density d h) (Eventually.of_forall fun X => by positivity)
    next => exact le_rfl
  apply (hasSum_iff_tendsto_nat_of_nonneg hn _).mpr
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := (tendsto_const_nhds (x:=(1:ℝ)/2)).sub residual_tendsto
  rw [sub_zero] at h
  apply h.congr
  intro Y
  rw [residual,sub_sub_cancel,oddThrough,sum_filter]

end MooreDensity
end
