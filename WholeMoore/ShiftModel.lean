module

public import ShiftedSlices
public import SoftCube
public import SliceNumerics
public import WidePass

/-!
# Conditional weights with the primes of m omitted

False fixes x and true fixes y. The unused first coordinate embeds
the two-dimensional average into the rectangular three-variable sieve.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox.Wide
open Finset
open scoped Classical

def sliceExponent (f : Bool) : ℝ := if f then 9/4 else 2

theorem sliceExponent_range (f : Bool) :
    1 ≤ sliceExponent f ∧ sliceExponent f ≤ 9/4 := by cases f <;> norm_num [sliceExponent]

def clippedShift (f : Bool) (e n : ℤ) (m a b i j p : ℕ) : ℝ :=
  if p.Prime ∧ 11 ≤ p ∧ ¬p ∣ m then
    if f then shiftedY e n m a b i j p else shiftedX e n m a b i j p
  else 0

abbrev clippedX := clippedShift false
abbrev clippedY := clippedShift true

def sliceRate (f : Bool) (e n : ℤ) (m p : ℕ) : ℝ :=
  if h : p.Prime ∧ 11 ≤ p ∧ ¬p ∣ m then
    letI : Fact p.Prime := ⟨h.1⟩
    if f then densityY e n p m else densityX e n p m
  else 0

theorem clipped_range (f : Bool) (e n : ℤ) (m a b i j p : ℕ) :
    0 ≤ clippedShift f e n m a b i j p ∧ clippedShift f e n m a b i j p ≤ 1 := by
  unfold clippedShift
  split
  · split
    · exact shiftedY_range _ _ _ _ _ _ _ _
    · exact shiftedX_range _ _ _ _ _ _ _ _
  exact ⟨le_rfl,zero_le_one⟩

theorem clipped_period (f : Bool) (e n : ℤ) (m a b p i j i' j' : ℕ)
    (hi : i ≡ i' [MOD p^2]) (hj : j ≡ j' [MOD p^2]) :
    clippedShift f e n m a b i j p = clippedShift f e n m a b i' j' p := by
  unfold clippedShift
  rw [shiftedX_period e n m a b p i j i' j' hi hj,
    shiftedY_period e n m a b p i j i' j' hi hj]

theorem clipped_mean (f : Bool) (e n : ℤ) (m a b p : ℕ) :
    (∑ i ∈ range (p^2), ∑ j ∈ range (p^2), clippedShift f e n m a b i j p) =
      (p:ℝ)^4 * sliceRate f e n m p := by
  by_cases h : p.Prime ∧ 11 ≤ p ∧ ¬p ∣ m
  · let : Fact p.Prime := ⟨h.1⟩
    cases f <;> simp only [clippedShift,h,ite_true,sliceRate,
      Bool.false_eq_true,ite_false]
    · exact shiftedX_mean e n m a b p h.2.2
    · exact shiftedY_mean e n m a b p h.2.2
  simp [clippedShift,sliceRate,h]

theorem sliceShape (f : Bool) (m : ℕ) {e n : ℤ} (he : e=1 ∨ e= -1)
    (hn : n=1 ∨ n= -1) : Soft.SliceShape m (sliceRate f e n m) (sliceExponent f) := by
  have h (p : ℕ) (hp : p.Prime) (hl : 5 ≤ p) (hm : ¬p ∣ m) :
      sliceExponent f / (p:ℝ) - 20/(p:ℝ)^2 ≤ sliceRate f e n m p ∧
      sliceRate f e n m p ≤ 3/(p:ℝ) := by
    let : Fact p.Prime := ⟨hp⟩
    have hmp : reduce p (m:R p) ≠ 0 := by rwa [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
    by_cases h' : 11 ≤ p
    · rw [sliceRate,dite_eq_left ⟨hp,h',hm⟩]
      cases f
      · exact densityX_bounds e n p h' he hn m hmp
      · have hd := densityY_bounds e n p h' he hn m hmp
        change (9/4:ℝ)/p-20/(p:ℝ)^2 ≤ densityY e n p m ∧ _
        rw [show (9/4:ℝ)/p = 9/(4*(p:ℝ)) by ring]
        exact hd
    have heq : sliceRate f e n m p = 0 := by simp [sliceRate,h']
    have hsm : (p:ℝ) ≤ 7 := by
      have h'' : p = 5 ∨ p = 7 := by interval_cases p <;> first | omega | contradiction
      rcases h'' with rfl|rfl <;> norm_num
    have hz : 0 < (p:ℝ) := by positivity
    rw [heq]
    refine ⟨?_,by positivity⟩
    have hbound := mul_le_mul_of_nonneg_right (sliceExponent_range f).2 hz.le
    field_simp
    linarith
  constructor
  · intro p hp hl
    by_cases hh : 11 ≤ p ∧ ¬p ∣ m
    · obtain ⟨hlo,hhi⟩ := h p hp hl hh.2
      have hv : 11 ≤ (p:ℝ) := by exact_mod_cast hh.1
      have hz : 0 < (p:ℝ) := by positivity
      refine ⟨le_trans ?_ hlo,hhi.trans ?_,hhi⟩
      · have hr : 2 ≤ sliceExponent f := by cases f <;> norm_num [sliceExponent]
        field_simp
        nlinarith
      · field_simp
        linarith
    have heq : sliceRate f e n m p = 0 := by simp [sliceRate,hh]
    rw [heq]
    exact ⟨le_rfl,by norm_num,by positivity⟩
  · exact fun p hp hl hm => (h p hp hl hm).1

theorem clipped_triple (f : Bool) (m a b N : ℕ) {e n : ℤ}
    (he : e=1 ∨ e= -1) (hn : n=1 ∨ n= -1) :
    Soft.Triple (smallP N) (sliceRate f e n m) (fun _ => clippedShift f e n m a b) := by
  have hp' (p : ℕ) (hp : p ∈ smallP N) := (small_mem.mp hp).2
  refine ⟨fun p hp => (hp' p hp).1,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hl,hu,_⟩ := (sliceShape f m he hn).bound p (hp' p hp).1 (hp' p hp).2
    exact ⟨hl,hu⟩
  · exact fun p _ _ i j => clipped_range f e n m a b i j p
  · exact fun p _ _ i j j' hj => clipped_period f e n m a b p i j i j' rfl hj
  · exact fun p _ _ i _ i' _ hi => sum_congr rfl fun j _ =>
      clipped_period f e n m a b p i j i' j hi rfl
  · intro p _
    rw [sum_const,card_range,nsmul_eq_mul,clipped_mean,Nat.cast_pow]
    ring

end MooreDensity.DetBox.Wide
end
