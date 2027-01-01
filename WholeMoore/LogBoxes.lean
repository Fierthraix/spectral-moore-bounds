module

public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Dyadic summation without a logarithmic loss

At fixed s = i + j the indices i and j − i each occur at most once
when i ≤ j. This controls the sum of the local sieve weights uniformly.
The two remaining sums are geometric, first increasing in s then
decreasing in the exponent of the third coordinate.
-/

@[expose] public section
noncomputable section
namespace MooreDensity

open Finset

def logZeta : ℝ := ∑' n : ℕ, 1 / (n:ℝ) ^ (3/2:ℝ)

def logConstant : ℝ := 16 * logZeta

theorem logZeta_nonneg : 0 ≤ logZeta := tsum_nonneg fun _ => by positivity

theorem logConstant_nonneg : 0 ≤ logConstant :=
  mul_nonneg (by norm_num) logZeta_nonneg

def logBoxes (X T : ℕ) (A : ℕ → ℕ → ℕ → ℝ) :=
  ∑ l ∈ Icc (Nat.log 2 T) (Nat.log 2 X / 2),
    ∑ s ∈ range (Nat.log 2 X - 2*l+1), ∑ i ∈ range (s/2+1), A i (s-i) l

private theorem index_weight (S : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f ↑S) :
    (∑ i ∈ S, 1 / (1 + (f i : ℝ)) ^ (3/2:ℝ)) ≤ logZeta := by
  let g (i : ℕ) := f i + 1
  have hg : Set.InjOn g ↑S := fun _ ha _ hb e => hf ha hb (Nat.add_right_cancel e)
  have h := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).sum_le_tsum
    (S.image g) (fun _ _ => by positivity)
  rw [sum_image hg] at h
  simpa only [logZeta, g, Nat.cast_add, Nat.cast_one, add_comm (1:ℝ)] using h

private theorem diagonal_weight (s : ℕ) :
    (∑ i ∈ range (s/2+1), 1 / (1 + ((min i (s-i-i) : ℕ) : ℝ)) ^ (3/2:ℝ)) ≤
      2 * logZeta := by
  have inj : Set.InjOn (fun i => s-i-i) (↑(range (s/2+1)) : Set ℕ) := by
    intro i hi j hj e
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    dsimp at e
    omega
  rw [two_mul]
  apply le_trans _ (add_le_add (index_weight (range (s/2+1)) id (Set.injOn_id _)) (index_weight _ _ inj))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  change _ ≤ 1 / (1 + (i:ℝ)) ^ (3/2:ℝ) + 1 / (1 + ((s-i-i:ℕ):ℝ)) ^ (3/2:ℝ)
  rcases le_total i (s-i-i) with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (by positivity)

private theorem geom_top (X l : ℕ) (hX : 0 < X) (hl : 2*l ≤ Nat.log 2 X) :
    (∑ s ∈ range (Nat.log 2 X - 2*l+1), (2:ℝ) ^ (s+l)) ≤
      2 * (X:ℝ) * (1/2:ℝ)^l := by
  simp_rw [pow_add (2:ℝ) _ l, ← sum_mul]
  rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]
  let n := Nat.log 2 X - 2*l
  have he : (2:ℝ)^(n + 2*l) ≤ X := by
    rw [show n + 2*l = Nat.log 2 X from Nat.sub_add_cancel hl]
    exact_mod_cast Nat.pow_log_le_self 2 hX.ne'
  rw [pow_add, Nat.mul_comm 2 l, pow_mul, sq] at he
  change ((2:ℝ)^(n+1)-1)/(2-1) * 2^l ≤ _
  rw [pow_succ,one_div,inv_pow,← div_eq_mul_inv]
  norm_num
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg ((2:ℝ)^l)]

private theorem geom_tail (T N : ℕ) :
    (∑ l ∈ Icc (Nat.log 2 T) N, (1/2:ℝ)^l) ≤ 4 / ((T:ℝ)+1) := by
  rw [← Ico_add_one_right_eq_Icc]
  apply le_trans (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num))
  have ht : (T:ℝ)+1 ≤ 2 ^ (Nat.log 2 T + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) T
  rw [pow_succ] at ht
  rw [one_div,inv_pow]
  field_simp
  linarith

private theorem log_diagonal (s l : ℕ) (A : ℕ → ℕ → ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbox : ∀ i j, i ≤ j → i+j = s →
      A i j l ≤ C*(2:ℝ)^(i+j+l)/(1+((min i (j-i):ℕ):ℝ))^(3/2:ℝ)) :
    (∑ i ∈ range (s/2+1), A i (s-i) l) ≤
      (2 * logZeta * C) * (2:ℝ)^(s+l) := by
  calc
    _ ≤ ∑ i ∈ range (s/2+1), (C*(2:ℝ)^(s+l)) *
        (1/(1+((min i (s-i-i):ℕ):ℝ))^(3/2:ℝ)) := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      have he : i+(s-i)=s := by omega
      have hb := hbox i (s-i) (by omega) he
      rw [he] at hb
      rwa [← mul_div_assoc, mul_one]
    _ ≤ C*(2:ℝ)^(s+l) * (2 * logZeta) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (diagonal_weight s) (by positivity)
    _ = _ := by ring

/-- The sum for a single orientation is O(X/(T+1)), uniformly in the cutoff. -/
theorem log_boxes (X T : ℕ) (hX : 0 < X) (A : ℕ → ℕ → ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hbox : ∀ i j l, i ≤ j → i+j+2*l ≤ Nat.log 2 X → T < 2^(l+1) →
      A i j l ≤ C*(2:ℝ)^(i+j+l)/(1+((min i (j-i):ℕ):ℝ))^(3/2:ℝ)) :
    logBoxes X T A ≤ logConstant*C*X/((T:ℝ)+1) := by
  have hz := logZeta_nonneg
  calc
    _ ≤ ∑ l ∈ Icc (Nat.log 2 T) (Nat.log 2 X / 2),
          (2 * logZeta * C) * (2 * (X:ℝ) * (1/2:ℝ)^l) := by
      unfold logBoxes
      apply sum_le_sum
      intro l hl
      obtain ⟨hl₁,hl₂⟩ := mem_Icc.mp hl
      have ht := Nat.lt_pow_of_log_lt (by decide : 1<2) (Nat.lt_succ_of_le hl₁)
      apply le_trans _ (mul_le_mul_of_nonneg_left (geom_top X l hX (by omega)) (by positivity))
      rw [mul_sum]
      apply sum_le_sum
      intro s hs
      have hs' := mem_range.mp hs
      exact log_diagonal s l A C hC fun i j hij he => hbox i j l hij (by omega) ht
    _ ≤ (2 * logZeta * C) * (2 * (X:ℝ) * (4 / ((T:ℝ)+1))) := by
      rw [← mul_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (geom_tail T _) (by positivity)) (by positivity)
    _ = _ := by unfold logConstant; ring

/-- Cover by boxes with both orientations. Repeated records or overlapping
boxes in the cover do not require any uniqueness assumptions. -/
theorem log_cover (X T : ℕ) (hX : 0 < X) (S : Finset ℕ)
    (A : Bool → ℕ → ℕ → ℕ → Finset ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hcov : ∀ k ∈ S, ∃ f i j l, i ≤ j ∧ i+j+2*l ≤ Nat.log 2 X ∧
      T < 2^(l+1) ∧ k ∈ A f i j l)
    (hbox : ∀ f i j l, i ≤ j → i+j+2*l ≤ Nat.log 2 X → T < 2^(l+1) →
      ((A f i j l).card:ℝ) ≤ C*(2:ℝ)^(i+j+l)/(1+((min i (j-i):ℕ):ℝ))^(3/2:ℝ)) :
    (S.card:ℝ) ≤ 2*logConstant*C*X/((T:ℝ)+1) := by
  let D (f : Bool) (l s : ℕ) := (range (s/2+1)).biUnion fun i => A f i (s-i) l
  let B (f : Bool) (l : ℕ) := (range (Nat.log 2 X - 2*l+1)).biUnion (D f l)
  let R (f : Bool) := (Icc (Nat.log 2 T) (Nat.log 2 X / 2)).biUnion (B f)
  have hs : S ⊆ univ.biUnion R := by
    intro k hk
    obtain ⟨f,i,j,l,hij,he,ht,ha⟩ := hcov k hk
    have htl := Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero l) ht
    refine mem_biUnion.mpr ⟨f,mem_univ _,mem_biUnion.mpr ⟨l,mem_Icc.mpr ⟨by omega,
      by omega⟩,mem_biUnion.mpr ⟨i+j, mem_range.mpr (by omega),
        mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),?_⟩⟩⟩⟩
    simpa only [Nat.add_sub_cancel_left] using ha
  have step (f : Bool) : ((R f).card:ℝ) ≤ logConstant*C*X/((T:ℝ)+1) := by
    refine le_trans ?_ (log_boxes X T hX (fun i j l => (A f i j l).card) C hC (hbox f))
    unfold logBoxes
    simp only [← Nat.cast_sum, Nat.cast_le]
    apply le_trans (card_biUnion_le (t := B f))
    apply sum_le_sum
    intro l _
    apply le_trans (card_biUnion_le (t := D f l))
    apply sum_le_sum
    intro s _
    exact card_biUnion_le
  calc
    _ ≤ ∑ f : Bool, ((R f).card:ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)
    _ ≤ ∑ _f : Bool, logConstant*C*X/((T:ℝ)+1) := sum_le_sum fun f _ => step f
    _ = _ := by simp; ring

end MooreDensity
end
