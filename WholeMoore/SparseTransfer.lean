module

public import BoundaryVariance
public import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Passing from m to prime predecessors q = 2m−1

The substitution q ↦ (q+1)/2 is injective on the progression 1 mod 4.
The prime number theorem in that progression then gives a normalized
limit of one half and infinitude for the successful degrees.
-/

@[expose] public section
noncomputable section
namespace MooreDensity
open Finset Filter Asymptotics Boundary
open scoped Classical Topology

def primeExceptions (F : ℕ → Prop) (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun q => q.Prime ∧ q%4=1 ∧ ¬F (q+1)

def primeSuccesses (F : ℕ → Prop) (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun q => q.Prime ∧ q%4=1 ∧ F (q+1)

theorem mem_primeExceptions {F : ℕ → Prop} {X q : ℕ} :
    q ∈ primeExceptions F X ↔ 1 ≤ q ∧ q ≤ X ∧ q.Prime ∧ q%4=1 ∧ ¬F (q+1) := by
  rw [primeExceptions,mem_filter,mem_Icc,and_assoc]

theorem mem_primeSuccesses {F : ℕ → Prop} {X q : ℕ} :
    q ∈ primeSuccesses F X ↔ 1 ≤ q ∧ q ≤ X ∧ q.Prime ∧ q%4=1 ∧ F (q+1) := by
  rw [primeSuccesses,mem_filter,mem_Icc,and_assoc]

private theorem prime_le (F : ℕ → Prop) (X : ℕ) :
    (primeExceptions F X).card ≤ (selected (fun m => Odd m ∧ ¬F (2*m)) X).card := by
  apply card_le_card_of_injOn (fun q => (q+1)/2)
  · intro q hq
    obtain ⟨h1,hu,hp,hm,hn⟩ := mem_primeExceptions.mp hq
    apply mem_selected.mpr
    change (q+1)/2 ∈ Icc 1 X ∧ (2*((q+1)/2)-1).Prime ∧ Odd ((q+1)/2) ∧ ¬F (2*((q+1)/2))
    rw [show 2*((q+1)/2) = q+1 by omega,Nat.add_sub_cancel]
    exact ⟨mem_Icc.mpr (by omega),hp,Nat.odd_iff.mpr (by omega),hn⟩
  · intro p hp q hq h
    change (p+1)/2 = (q+1)/2 at h
    have := (mem_primeExceptions.mp hp).2.2.2.1
    have := (mem_primeExceptions.mp hq).2.2.2.1
    omega

theorem prime_little {F : ℕ → Prop} (h : Sparse (fun m => Odd m ∧ ¬F (2*m))) :
    (fun X : ℕ => ((primeExceptions F X).card : ℝ)) =o[atTop]
    (fun X : ℕ => (X:ℝ) / Real.log X) := by
  refine isLittleO_iff.mpr (fun ε hε => ?_)
  filter_upwards [h.bound hε] with X hx
  rw [Real.norm_of_nonneg (by positivity)] at hx ⊢
  exact (Nat.cast_le.mpr (prime_le F X)).trans hx

private theorem count_split (F : ℕ → Prop) (X : ℕ) :
    (primeSuccesses F X).card + (primeExceptions F X).card =
      ((Ioc 0 X).filter fun q => q.Prime ∧ q ≡ 1 [MOD 4]).card := by
  have hd : Disjoint (primeSuccesses F X) (primeExceptions F X) := by
    rw [Finset.disjoint_left]
    intro q h h'
    exact (mem_primeExceptions.mp h').2.2.2.2 (mem_primeSuccesses.mp h).2.2.2.2
  rw [← card_union_of_disjoint hd]
  apply congrArg card
  ext q
  rw [mem_union,mem_primeSuccesses,mem_primeExceptions,mem_filter,mem_Ioc]
  change (1 ≤ q ∧ q ≤ X ∧ q.Prime ∧ q%4=1 ∧ F (q+1)) ∨
    (1 ≤ q ∧ q ≤ X ∧ q.Prime ∧ q%4=1 ∧ ¬F (q+1)) ↔
      (0 < q ∧ q ≤ X) ∧ q.Prime ∧ q%4=1
  grind

/-- Normalized prime count for the successful part of the progression. -/
theorem prime_half {F : ℕ → Prop} (h : Sparse (fun m => Odd m ∧ ¬F (2*m))) :
    Tendsto (fun X : ℕ => ((primeSuccesses F X).card : ℝ) * Real.log X / X)
      atTop (𝓝 (1/2)) := by
  have h₁ := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop
    (by decide : Nat.Coprime 1 4)).comp tendsto_natCast_atTop_atTop
  have h₂ := (prime_little h).tendsto_div_nhds_zero
  have ht := h₁.sub h₂
  have h4 : Nat.totient 4 = 2 := by
    rw [show 4=2^2 by decide,Nat.totient_prime_pow Nat.prime_two (by decide)]
    decide
  rw [sub_zero,h4,Nat.cast_ofNat,← one_div] at ht
  apply ht.congr
  intro X
  simp only [Function.comp_apply,Nat.floor_natCast,← count_split F X,Nat.cast_add,
    div_div_eq_mul_div,add_mul,add_div,add_sub_cancel_right]

theorem prime_infinite {F : ℕ → Prop} (h : Sparse (fun m => Odd m ∧ ¬F (2*m))) :
    Set.Infinite {q : ℕ | q.Prime ∧ q%4=1 ∧ F (q+1)} := by
  intro hf
  have hu (X : ℕ) : (primeSuccesses F X).card ≤ hf.toFinset.card := by
    apply card_le_card
    intro q hq
    exact hf.mem_toFinset.mpr (mem_primeSuccesses.mp hq).2.2
  have hl := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul (hf.toFinset.card:ℝ)
  rw [mul_zero] at hl
  have hz : Tendsto (fun X : ℕ => ((primeSuccesses F X).card : ℝ) * Real.log X / X)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    · filter_upwards [eventually_gt_atTop 1] with X hx
      have := Real.log_pos (show (1:ℝ)<X by exact_mod_cast hx)
      positivity
    · filter_upwards [eventually_gt_atTop 1] with X hx
      have := Real.log_pos (show (1:ℝ)<X by exact_mod_cast hx)
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hu X)) (by positivity)
  have := tendsto_nhds_unique (prime_half h) hz
  norm_num at this

end MooreDensity
end
