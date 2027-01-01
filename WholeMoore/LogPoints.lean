module

public import Grid
public import LogRows
public import LogNumerics
public import CubeBound
public import DetMean
public import PrimeScales

/-!
# Uniform sieve in determinant coordinates
-/

@[expose] public section
namespace MooreDensity.DetBox
noncomputable section


open Finset
open scoped Classical

def baseLength (i : ℕ) := 2^(i+1)
def sideLength (i l : ℕ) := 2^(i+l+2)
def rowLength (i j : ℕ) := 2^(j-i+1)
def short (i j : ℕ) := min i (j-i)

def bad (f : Bool) (e n : ℤ) := badIndicator f e n (seedA f) (seedB f)

def points (f : Bool) (i j l : ℕ) (e n : ℤ) : Finset (ℕ × ℕ × ℕ) :=
  (range (baseLength i) ×ˢ range (sideLength i l) ×ˢ range (rowLength i j)).filter
    (fun w => ∀ p ∈ smallP (short i j), bad f e n w.1 w.2.1 w.2.2 p = 0)

lemma bad_triple (f : Bool) (m : ℕ) {e n : ℤ} (he : e=1 ∨ e= -1) (hn : n=1 ∨ n= -1) :
    Triple (smallP m) logDensity (bad f e n) := by
  have H (p : ℕ) (hp : p ∈ smallP m) := (small_mem.mp hp).2
  refine ⟨fun p hp => (H p hp).1,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨h₀,h₁,_⟩ := logDensity_bounds p (H p hp).2
    exact ⟨h₀.le,h₁⟩
  · exact fun p hp r s t => bad_bit f _ _ _ _ r s t p (H p hp).1
  · exact fun p hp r s t t' => bad_period f _ _ _ _ r s t t' p (H p hp).1
  · exact fun p hp r s r' s' => bad_invariant f _ _ _ _ r s r' s' p (H p hp).1
  · intro p hp
    have := (H p hp).2
    exact bad_mean f e n (seedA f) (seedB f) p (H p hp).1 (by omega) he hn

theorem points_bound :
    ∃ C : ℝ, 0<C ∧ ∀ (f : Bool) (i j l : ℕ) (e n : ℤ),
      i ≤ j → (e=1 ∨ e= -1) → (n=1 ∨ n= -1) →
      ((points f i j l e n).card:ℝ) ≤
        C*(2:ℝ)^(i+j+l)/(1+((short i j:ℕ):ℝ))^(3/2:ℝ) := by
  obtain ⟨C,hC,h⟩ := log_numerics
  refine ⟨16*C,by positivity,?_⟩
  intro f i j l e n hij he hn
  let m := short i j
  have hu : 2^m ≤ baseLength i := Nat.pow_le_pow_right (by decide)
    (by unfold m short; omega)
  have hv : 2^m ≤ sideLength i l := Nat.pow_le_pow_right (by decide)
    (by unfold m short; omega)
  have hw : 2^m ≤ rowLength i j := Nat.pow_le_pow_right (by decide)
    (by unfold m short; omega)
  have hd : 1 ≤ level m := Nat.one_le_pow _ _ (by decide)
  apply le_trans ((bad_triple f m he hn).bound_sift hd (by positivity) hu hv hw _ ?_)
  · rw [Nat.cast_pow,Nat.cast_ofNat]
    apply le_trans (mul_le_mul_of_nonneg_left (h m) (by positivity))
    have heq : (baseLength i:ℝ)*sideLength i l*rowLength i j = 16*(2:ℝ)^(i+j+l) := by
      unfold baseLength sideLength rowLength
      push_cast
      rw [←pow_add,←pow_add,show i+1+(i+l+2)+(j-i+1) = 4+(i+j+l) by omega,pow_add]
      norm_num
    rw [heq]
    unfold m
    exact le_of_eq (by ring)
  · intro w hw
    rw [points,mem_filter,mem_product,mem_product,mem_range,mem_range,mem_range] at hw
    exact ⟨hw.1.1,hw.1.2.1,hw.1.2.2,hw.2⟩

end
end MooreDensity.DetBox

