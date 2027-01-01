module

public import FixedSeries
public import TailDivisors

/-!
# Upper densities for the short Pythagorean alternatives

For bounded parameters the count in one progression differs from its
main term by at most one on the upper side. Larger d imply a square
divisor n² of k with n > d. This gives a uniform tail before either
limit is taken.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox
open Finset Filter
open scoped Topology Classical

def pythGaps (X T : ℕ) :=
  (Icc 1 X).filter fun k => ∃ a, Pythagorean k a ∧ (T+2)*(k-a) ≤ k

private def congruentDegrees (X d e : ℕ) :=
  (Icc 1 X).filter (TripleResidues (d^2+e^2) (d^2-e^2))

private theorem progression_count {X T d e : ℕ} (h : eligible T d e) :
    ((congruentDegrees X d e).card:ℝ) ≤ X * tripleTerm d e + 1 := by
  let m := 4*(d^4-e^4)^2
  have hcard : (congruentDegrees X d e).card ≤ X/m+1 := by
    rw [← card_range (X/m+1)]
    apply card_le_card_of_injOn (fun k => k/m)
    · intro k hk
      have hle := (mem_Icc.mp (mem_filter.mp hk).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
    · intro i hi j hj he
      have hm := (mem_filter.mp hi).2.same (mem_filter.mp hj).2
      rw [h.area.1] at hm
      change i%m=j%m at hm
      change i/m=j/m at he
      have hf := Nat.mod_add_div i m
      rw [hm, he, Nat.mod_add_div] at hf
      exact hf.symm
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  apply add_le_add_left
  unfold tripleTerm m
  rw [← mul_div_assoc, mul_one]
  exact Nat.cast_div_le.trans_eq (by rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow])

private def smallDegrees (X T B : ℕ) :=
  (Icc 1 B).biUnion fun d => (parameters T d).biUnion fun e => congruentDegrees X d e

private theorem small_count (X T B : ℕ) :
    ((smallDegrees X T B).card:ℝ) ≤ X * tripleBound T + (B:ℝ)^2 := by
  have step (d : ℕ) (hd : d ∈ Icc 1 B) :
      (((parameters T d).biUnion fun e => congruentDegrees X d e).card:ℝ) ≤
        X * tripleRow T d + B := by
    have hp : (parameters T d).card ≤ B := by
      apply le_trans (card_le_card (filter_subset _ _))
      rw [Nat.card_Icc,Nat.add_sub_cancel]
      exact (mem_Icc.mp hd).2
    calc
      _ ≤ ∑ e ∈ parameters T d, ((congruentDegrees X d e).card:ℝ) := by
        rw [← Nat.cast_sum]
        exact Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ e ∈ parameters T d, (X * tripleTerm d e + 1) :=
        sum_le_sum fun e he => progression_count (mem_filter.mp he).2
      _ ≤ _ := by
        rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
        exact add_le_add_right (Nat.cast_le.mpr hp) _
  calc
    _ ≤ ∑ d ∈ Icc 1 B, (((parameters T d).biUnion fun e => congruentDegrees X d e).card:ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ d ∈ Icc 1 B, (X * tripleRow T d + B) := sum_le_sum step
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,sq]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (triple_bound_partial T B) (by positivity)) _

private def largeDegrees (X B : ℕ) :=
  (Ioc B X).biUnion fun n => (range X.succ).filter fun k => k ≠ 0 ∧ n^2 ∣ k

private theorem large_count (X B : ℕ) :
    ((largeDegrees X B).card:ℝ) ≤ X * (2/((B:ℝ)+1)) := by
  calc
    _ ≤ ∑ n ∈ Ioc B X, ((X/n^2:ℕ):ℝ) := by
      rw [← Nat.cast_sum]
      apply Nat.cast_le.mpr
      simp_rw [← Nat.card_multiples']
      exact card_biUnion_le
    _ ≤ ∑ n ∈ Ioc B X, (X:ℝ) * (1/(n:ℝ)^2) := by
      apply sum_le_sum
      intro n _
      rw [← mul_div_assoc,mul_one,← Nat.cast_pow]
      exact Nat.cast_div_le
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (inverse_sq_tail B X) (by positivity)

theorem pyth_count (X T B : ℕ) :
    ((pythGaps X T).card:ℝ) ≤ X * tripleBound T + (B:ℝ)^2 + X * (2/((B:ℝ)+1)) := by
  have hsub : pythGaps X T ⊆ smallDegrees X T B ∪ largeDegrees X B := by
    intro k hk
    obtain ⟨hi,a,ha,ht⟩ := mem_filter.mp hk
    obtain ⟨d,e,he,hr⟩ := ha.euclid ht
    have hd := he.2.1
    rcases le_or_gt d B with hb|hb
    · apply mem_union_left
      exact mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨by omega,hb⟩,
        mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_Icc.mpr ⟨he.1,hd.le⟩,he⟩,
          mem_filter.mpr ⟨hi,hr⟩⟩⟩
    · obtain ⟨hp,hk⟩ := mem_Icc.mp hi
      have hn : B < d^2+e^2 :=
        lt_of_lt_of_le hb ((Nat.le_self_pow (by decide : 2 ≠ 0) d).trans (Nat.le_add_right _ _))
      have hnn : d^2+e^2 ≤ k := Nat.le_of_dvd hp
        (dvd_trans (dvd_pow_self _ (by decide)) hr.divides)
      apply mem_union_right
      exact mem_biUnion.mpr ⟨d^2+e^2,mem_Ioc.mpr ⟨hn,hnn.trans hk⟩,
        mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,hr.divides⟩⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (small_count X T B) (large_count X B)

/-- Transfer the bound whenever the exceptional degrees have density zero. -/
theorem pyth_transfer (T : ℕ) (A E : ℕ → Finset ℕ)
    (hsub : ∀ X, A X ⊆ pythGaps X T ∪ E X)
    (hE : Tendsto (fun X : ℕ => ((E X).card:ℝ)/X) atTop (𝓝 0)) :
    limsup (fun X : ℕ => ((A X).card:ℝ)/X) atTop ≤ tripleBound T := by
  have hn : Tendsto (fun B : ℕ => (B:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun B : ℕ => (B:ℝ))
      (fun B => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hlim := (tendsto_const_nhds (x:=tripleBound T)).add
    ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop hn)
  rw [add_zero] at hlim
  apply ge_of_tendsto hlim
  refine Eventually.of_forall fun B => ?_
  have ht := (((tendsto_const_nhds (x:=tripleBound T)).add
    ((tendsto_const_nhds (x:=(B:ℝ)^2)).div_atTop tendsto_natCast_atTop_atTop)).add
      (tendsto_const_nhds (x:=2/((B:ℝ)+1)))).add hE
  rw [add_zero,add_zero] at ht
  have hb : IsBoundedUnder (· ≥ ·) atTop (fun X : ℕ => ((A X).card:ℝ)/X) :=
    ⟨0,eventually_map.mpr (Eventually.of_forall fun X => by positivity)⟩
  change _ ≤ tripleBound T + 2/((B:ℝ)+1)
  rw [← ht.limsup_eq]
  apply limsup_le_limsup _ hb.isCoboundedUnder_le ht.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop 0] with X hX
  have hc := (card_le_card (hsub X)).trans (card_union_le _ _)
  have ha : ((A X).card:ℝ) ≤ ((pythGaps X T).card:ℝ) + ((E X).card:ℝ) := by
    exact_mod_cast hc
  apply le_trans (div_le_div_of_nonneg_right
    (ha.trans (add_le_add_left (pyth_count X T B) _)) (by positivity))
  simp only [add_div]
  rw [mul_div_cancel_left₀ _ (show (X:ℝ) ≠ 0 by positivity),
    mul_div_cancel_left₀ _ (show (X:ℝ) ≠ 0 by positivity)]

theorem pyth_limsup (T : ℕ) :
    limsup (fun X : ℕ => ((pythGaps X T).card:ℝ)/X) atTop ≤ tripleBound T :=
  pyth_transfer T (fun X => pythGaps X T) (fun _ => ∅)
    (fun _ => subset_union_left) (by simp)

theorem pyth_tiny (T : ℕ) :
    limsup (fun X : ℕ => ((pythGaps X T).card:ℝ)/X) atTop < 1/200000 :=
  (pyth_limsup T).trans_lt (triple_bound_strict T)

theorem pyth_decay (T : ℕ) :
    limsup (fun X : ℕ => ((pythGaps X T).card:ℝ)/X) atTop ≤
      (64/1350) / ((T:ℝ)+1)^(7/2:ℝ) :=
  (pyth_limsup T).trans (triple_bound_decay T)

end MooreDensity.DetBox
end
