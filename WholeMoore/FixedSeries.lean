module

public import FixedEuclid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The sum of progression densities

The cutoff inequality forces e < d / (⌊√(T+1)⌋+1). The contribution at
each d is bounded by a constant times d⁻⁷ divided by the same cutoff.
A telescoping estimate then gives the seventh power of its reciprocal.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox

open Finset

def parameters (T d : ℕ) := (Icc 1 d).filter (eligible T d)

def tripleTerm (d e : ℕ) : ℝ := 1 / (4 * ((d^4-e^4:ℕ):ℝ)^2)

def tripleRow (T d : ℕ) : ℝ := ∑ e ∈ parameters T d, tripleTerm d e

def tripleSum (T B : ℕ) : ℝ := ∑ d ∈ Icc 1 B, tripleRow T d

theorem tripleRow_nonneg (T d : ℕ) : 0 ≤ tripleRow T d :=
  sum_nonneg fun _ _ => by unfold tripleTerm; positivity

theorem first_eight : tripleSum 0 8 ≤ 475/100000000 := by
  have cert : (∑ d ∈ Icc 1 8, ∑ e ∈ parameters 0 d,
      1 / (4 * ((d^4-e^4:ℕ):ℚ)^2)) ≤ (475/100000000:ℚ) := by decide +kernel
  unfold tripleSum tripleRow tripleTerm
  have h := (Rat.cast_le (K := ℝ)).mpr cert
  push_cast at h
  exact h

private theorem step_cost {d : ℕ} (hd : 2 ≤ d) :
    6 / (d:ℝ)^7 ≤ 1 / ((d-1:ℕ):ℝ)^6 - 1 / (d:ℝ)^6 := by
  have hp : 0 < d-1 := by omega
  have hd' : (d:ℝ) = ((d-1:ℕ):ℝ)+1 := by exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ d by omega)).symm
  rw [hd']
  set z := ((d-1:ℕ):ℝ)
  have hz : 0 < z := by unfold z; exact_mod_cast hp
  field_simp
  ring_nf

  exact le_add_of_nonneg_left (by positivity)

private theorem term_le {T d e : ℕ} (h : eligible T d e) :
    tripleTerm d e ≤ 64 / (225 * (d:ℝ)^8) := by
  have hd := h.2.1
  have hd' : 0 < d := by omega
  have h₀ : 0 < d^4-e^4 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hd (by decide))
  have he : 15*(d:ℝ)^4 ≤ 16*((d^4-e^4:ℕ):ℝ) := by exact_mod_cast h.area.2
  have hh := pow_le_pow_left₀ (by positivity) he 2
  unfold tripleTerm
  field_simp
  nlinarith

private theorem row_le (T d : ℕ) (hd : 0 < d) :
    tripleRow T d ≤ 64 / (225 * rootCut T) * (1 / (d:ℝ)^7) := by
  have hc : 0 < rootCut T := by have := rootCut_two T; omega
  have hsub : parameters T d ⊆ Icc 1 (d / rootCut T) := by
    intro e he
    have h := (mem_filter.mp he).2
    exact mem_Icc.mpr ⟨h.1,(Nat.le_div_iff_mul_le hc).mpr
      ((mul_comm _ _).trans_le h.size.le)⟩
  have hle : ((parameters T d).card:ℝ) ≤ (d:ℝ) / rootCut T := by
    have h₁ := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h₁
    exact (Nat.cast_le.mpr h₁).trans Nat.cast_div_le
  calc
    _ ≤ ∑ _e ∈ parameters T d, 64 / (225 * (d:ℝ)^8) :=
      sum_le_sum fun _ he => term_le (mem_filter.mp he).2
    _ ≤ (d:ℝ) / rootCut T * (64 / (225 * (d:ℝ)^8)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hle (by positivity)
    _ = _ := by field_simp

private theorem seventh_tail (A B : ℕ) (hA : 0 < A) :
    (∑ d ∈ Ioc A B, 1 / (d:ℝ)^7) ≤ 1 / (6*(A:ℝ)^6) := by
  by_cases h : A ≤ B
  · have he : Ioc A B = Ico (A+1) (B+1) := by
      ext d
      rw [mem_Ioc,mem_Ico]
      omega
    let f (d : ℕ) := -(1 : ℝ) / ((d-1:ℕ):ℝ)^6
    rw [he]
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 6)
    rw [mul_sum]
    calc
      _ ≤ ∑ d ∈ Ico (A+1) (B+1), (f (d+1)-f d) := by
        apply sum_le_sum
        intro d hd
        have hd' := (mem_Ico.mp hd).1
        unfold f
        rw [Nat.add_sub_cancel, ← mul_div_assoc, mul_one, neg_div, neg_div,
          sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
        exact step_cost (by omega)
      _ = f (B+1)-f (A+1) := sum_Ico_sub f (by omega)
      _ ≤ _ := by
        unfold f
        rw [Nat.add_sub_cancel,Nat.add_sub_cancel,neg_div,neg_div,sub_neg_eq_add]
        exact (add_le_of_nonpos_left (by simp only [neg_nonpos]; positivity)).trans_eq
          (by field_simp)
  · rw [Ioc_eq_empty_of_le (le_of_not_ge h), sum_empty]
    positivity

private theorem split_cost (T A B : ℕ) (hA : 0 < A) :
    tripleSum T B ≤ tripleSum T A + 64 / (1350 * rootCut T * (A:ℝ)^6) := by
  have hi : Icc 1 B ⊆ Icc 1 A ∪ Ioc A B := by
    intro d h
    rw [mem_union,mem_Icc,mem_Ioc]
    have := mem_Icc.mp h
    omega
  have hdis : Disjoint (Icc 1 A) (Ioc A B) :=
    disjoint_left.mpr fun _ h h' => (mem_Ioc.mp h').1.not_ge (mem_Icc.mp h).2
  unfold tripleSum
  apply le_trans (sum_le_sum_of_subset_of_nonneg hi (fun d _ _ => tripleRow_nonneg T d))
  rw [sum_union hdis]
  apply add_le_add_right
  refine (sum_le_sum (fun d hd => row_le T d (by have := (mem_Ioc.mp hd).1; omega))).trans ?_
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (seventh_tail A B hA) (by positivity))
  exact le_of_eq (by ring)

theorem triple_tiny (B : ℕ) : tripleSum 0 B ≤ 49/10000000 := by
  refine (split_cost 0 8 B (by decide)).trans ?_
  rw [show rootCut 0 = 2 by decide]
  norm_num
  linarith [first_eight]

theorem triple_decay (T B : ℕ) :
    tripleSum T B ≤ (64/1350) / ((T:ℝ)+1)^(7/2:ℝ) := by
  have hr := rootCut_two T
  have hzero : tripleSum T (rootCut T) = 0 := by
    apply sum_eq_zero
    intro d hd
    apply sum_eq_zero
    intro e he
    have h := (mem_filter.mp he).2
    have hh := Nat.le_mul_of_pos_right (rootCut T) h.1
    exact False.elim (h.size.not_ge ((mem_Icc.mp hd).2.trans hh))
  apply le_trans (split_cost T _ B (by omega : 0 < rootCut T))
  rw [hzero, zero_add, show (7/2:ℝ) = (1/2:ℝ) * ((7:ℕ):ℝ) by norm_num,
    Real.rpow_mul_natCast (by positivity), ← Real.sqrt_eq_rpow]
  have hs : Real.sqrt ((T:ℝ)+1) ≤ (rootCut T:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by
      unfold rootCut
      exact_mod_cast (Nat.lt_succ_sqrt' (T+1)).le⟩
  rw [show 64 / (1350 * (rootCut T:ℝ) * (rootCut T:ℝ)^6) =
    (64/1350) / (rootCut T:ℝ)^7 by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hs 7)

theorem triple_row_le_zero_cut (T d : ℕ) : tripleRow T d ≤ tripleRow 0 d := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro e he
    obtain ⟨he,h₁,h₂,h₃,h₄,h₅⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he,h₁,h₂,h₃,h₄,(Nat.mul_le_mul_right _ (by omega : 0+1 ≤ T+1)).trans h₅⟩
  · intro e _ _
    unfold tripleTerm
    positivity

def tripleBound (T : ℕ) := ∑' d : ℕ, tripleRow T d

private theorem row_range (T N : ℕ) : ∑ d ∈ range N, tripleRow T d ≤ tripleSum T N := by
  have hz : tripleRow T 0 = 0 := by simp [tripleRow,parameters]
  have hi : range N ⊆ insert 0 (Icc 1 N) := by
    intro d hd
    rw [mem_insert,mem_Icc]
    have := mem_range.mp hd
    omega
  apply le_trans (sum_le_sum_of_subset_of_nonneg hi (fun d _ _ => tripleRow_nonneg T d))
  rw [sum_insert (by simp),hz,zero_add]
  exact le_rfl

private theorem row_range_tiny (T N : ℕ) : ∑ d ∈ range N, tripleRow T d ≤ 49/10000000 :=
  (row_range T N).trans ((sum_le_sum fun d _ => triple_row_le_zero_cut T d).trans (triple_tiny N))

theorem triple_summable (T : ℕ) : Summable (tripleRow T) :=
  summable_of_sum_range_le (tripleRow_nonneg T) (row_range_tiny T)

theorem triple_bound_partial (T B : ℕ) : tripleSum T B ≤ tripleBound T :=
  (triple_summable T).sum_le_tsum _ (fun d _ => tripleRow_nonneg T d)

theorem triple_bound_tiny (T : ℕ) : tripleBound T ≤ 49/10000000 :=
  le_of_tendsto ((triple_summable T).hasSum.tendsto_sum_nat)
    (Filter.Eventually.of_forall (row_range_tiny T))

theorem triple_bound_decay (T : ℕ) :
    tripleBound T ≤ (64/1350) / ((T:ℝ)+1)^(7/2:ℝ) :=
  le_of_tendsto ((triple_summable T).hasSum.tendsto_sum_nat)
    (Filter.Eventually.of_forall (fun N => (row_range T N).trans (triple_decay T N)))

theorem triple_bound_strict (T : ℕ) : tripleBound T < 1/200000 :=
  lt_of_le_of_lt (triple_bound_tiny T) (by norm_num)

end MooreDensity.DetBox
end
