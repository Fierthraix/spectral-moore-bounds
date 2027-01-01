module

public import TailDivisors
public import TailSlice

/-!
# Counting all square divisors in the tail

The sieve level E is the integer eighth root of X. Squares with
root up to E² are treated by the sieve and larger roots by the
trivial progression count. The estimate is uniform in Y.
-/

@[expose] public section
noncomputable section
namespace MooreDensity

open Finset Filter Asymptotics Real
open scoped Classical Topology

/-- Primes q ≤ X for which some d > Y has d² dividing q+1. -/
def squareTail (X Y : ℕ) : Finset ℕ :=
  X.primesLE.filter fun q => ∃ d : ℕ, Y < d ∧ d^2 ∣ q+1

theorem mem_squareTail {X Y q : ℕ} :
    q ∈ squareTail X Y ↔ q ≤ X ∧ q.Prime ∧ ∃ d : ℕ, Y < d ∧ d^2 ∣ q+1 := by
  rw [squareTail,mem_filter,Nat.mem_primesLE,and_assoc]

private theorem large_slice_le (X E d : ℕ) (hd : 0<d) :
    ((squareSlice X E d).card : ℝ) ≤ ((X:ℝ)+1) * (1/(d:ℝ)^2) := by
  have h : (squareSlice X E d).card ≤ (Ioc 0 ((X+1)/d^2)).card := by
    apply card_le_card_of_injOn (fun q => (q+1)/d^2)
    · intro q hq
      obtain ⟨hu,_,_,hdiv⟩ := mem_squareSlice.mp hq
      exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) (by positivity),
        Nat.div_le_div_right (Nat.succ_le_succ hu)⟩
    · intro q hq r hr he
      apply Nat.succ.inj
      exact (Nat.mul_div_cancel' (mem_squareSlice.mp hq).2.2.2).symm.trans
        ((congrArg (d^2 * ·) he).trans (Nat.mul_div_cancel' (mem_squareSlice.mp hr).2.2.2))
  rw [Nat.card_Ioc,Nat.sub_zero] at h
  rw [← div_eq_mul_one_div]
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast (Nat.mul_le_mul_right (d^2) h).trans (Nat.div_mul_le_self _ _)

private theorem large_slices (X E : ℕ) :
    (∑ d ∈ Ioc (E^2) (X+1), ((squareSlice X E d).card:ℝ)) ≤
      ((X:ℝ)+1) * (2/((E:ℝ)^2+1)) := by
  refine (sum_le_sum (fun d hd =>
    large_slice_le X E d (Nat.zero_lt_of_lt (mem_Ioc.mp hd).1))).trans ?_
  rw [← mul_sum]
  have h := inverse_sq_tail (E^2) (X+1)
  rw [Nat.cast_pow] at h
  exact mul_le_mul_of_nonneg_left h (by positivity)

private theorem small_slices {X E : ℕ} (hX : 1<X) (hE : 0<E)
    (hle : E^8 ≤ X) (hlt : X < (E+1)^8) (Y : ℕ) :
    (∑ d ∈ Ioc Y (E^2), ((squareSlice X E d).card:ℝ)) ≤
      144*((X:ℝ)/log X)*(4/((Y:ℝ)+1)) + 2*(E:ℝ)^6 := by
  have hdX (d : ℕ) (hd : d ∈ Ioc Y (E^2)) : d^2 ≤ X := by
    refine (Nat.pow_le_pow_left (mem_Ioc.mp hd).2 2).trans ?_
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hE (by decide : 2*2 ≤ 8)).trans hle
  have hl := log_pos (show (1:ℝ)<X by exact_mod_cast hX)
  refine (sum_le_sum (fun d hd => square_slice_le hX hE hlt
    (Nat.zero_lt_of_lt (mem_Ioc.mp hd).1) (hdX d hd))).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (divisor_tail Y (E^2)) (by positivity)
  · have hc : ((Ioc Y (E^2)).card:ℝ) ≤ (E:ℝ)^2 := by
      rw [Nat.card_Ioc]
      exact_mod_cast Nat.sub_le (E^2) Y
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by ring))

theorem square_tail_bound {X E : ℕ} (hX : 1<X) (hE : 0<E)
    (hle : E^8 ≤ X) (hlt : X < (E+1)^8) (Y : ℕ) :
    ((squareTail X Y).card:ℝ) ≤ (E:ℝ) +
      (144*((X:ℝ)/log X)*(4/((Y:ℝ)+1)) + 2*(E:ℝ)^6) +
      ((X:ℝ)+1) * (2/((E:ℝ)^2+1)) := by
  have hs : squareTail X Y ⊆ Ioc 0 E ∪ ((Ioc Y (E^2)).biUnion (squareSlice X E)) ∪
      ((Ioc (E^2) (X+1)).biUnion (squareSlice X E)) := by
    intro q hq
    obtain ⟨hu,hp,d,hd,hdiv⟩ := mem_squareTail.mp hq
    by_cases h : q ≤ E
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_Ioc.mpr ⟨hp.pos,h⟩))))
    have ht := mem_squareSlice.mpr ⟨hu,hp,lt_of_not_ge h,hdiv⟩
    rcases le_or_gt d (E^2) with hd'|hd'
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_biUnion.mpr
        ⟨d,mem_Ioc.mpr ⟨hd,hd'⟩,ht⟩))))
    · have hdq := Nat.le_of_dvd (by omega : 0<q+1) (dvd_trans (dvd_pow_self d (by decide)) hdiv)
      exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨d,mem_Ioc.mpr ⟨hd',by omega⟩,ht⟩))
  have hc := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_biUnion_le))
      card_biUnion_le))
  rw [Nat.card_Ioc,Nat.sub_zero] at hc
  have hr := (Nat.cast_le (α:=ℝ)).mpr hc
  simp only [Nat.cast_add,Nat.cast_sum] at hr
  exact hr.trans (add_le_add (add_le_add le_rfl (small_slices hX hE hle hlt Y))
    (large_slices X E))

end MooreDensity
end
