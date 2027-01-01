module

public import PrimeScales
public import CellBit

/-!
# Local congruences certify membership in a bounded union of sifted sets
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open Finset
open scoped Classical

def smallB (flip sg : Bool) (u v p : ℕ) : ℝ :=
  if flip then cellBit sg v u p else cellBit sg u v p

lemma first_sieve (i : ℕ) (flip sg : Bool) :
    Small (smallP i) oddDensity (smallB flip sg) := by
  have H (p) (hp : p ∈ smallP i) := (small_mem.mp hp).2
  refine ⟨fun p h => (H p h).1, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨h,h',_⟩ := oddDensity_bounds p (H p hp).2
    exact ⟨h.le,h'⟩
  · intro p hp u v
    cases flip <;> exact cellBit_bit sg p (H p hp).1 _ _
  · intro p hp u v u' v' hu hv
    cases flip
    · exact cellBit_period sg p (H p hp).1 u v u' v' hu hv
    · exact cellBit_period sg p (H p hp).1 v u v' u' hv hu
  · intro p hp
    have h := cellBit_mean sg p (H p hp).1 (H p hp).2
    cases flip
    · exact h
    · rw [sum_comm]
      exact h

lemma admissible_pass {x z i : ℕ} (h : admissible x z) (ht : threshold i < 2*x*z-1) :
    ∃ sg : Bool, ∀ p ∈ smallP i, cellBit sg x z p = 0 := by
  obtain ⟨_,_,hz,H,hq⟩ := h
  refine ⟨decide (x%4=3),fun p hp => ?_⟩
  obtain ⟨hp₁,hp₂,hp₃⟩ := small_mem.mp hp
  let : Fact p.Prime := ⟨hp₂⟩
  have hh := H.avoid (by obtain ⟨k,hk⟩ := hz; omega) hq p (by omega) (hp₁.trans_lt ht)
  simp only [cellBit, dite_eq_left hp₂, decide_eq_true_eq, ite_eq_right hh]

lemma orient_pass {u v i : ℕ} {flip : Bool} (h : orient flip u v)
    (ht : threshold i < 2*u*v-1) :
    (2*u*v-1).Prime ∧ ∃ sg, ∀ p ∈ smallP i, smallB flip sg u v p = 0 := by
  cases flip
  · change admissible u v at h
    exact ⟨h.2.2.2.2, admissible_pass h ht⟩
  · change admissible v u at h
    rw [mul_right_comm] at ht ⊢
    exact ⟨h.2.2.2.2, admissible_pass h ht⟩

def sifted (flip sg : Bool) (i j t : ℕ) :=
  (boxPairs flip i j).filter fun w =>
    (∀ p ∈ smallP i, smallB flip sg w.1 w.2 p = 0) ∧
    (∀ p ∈ largeP i j, bigB t w.1 w.2 p = 0)

def choices : Finset (Bool × ℕ) := univ ×ˢ range 4001

set_option maxRecDepth 4096 in
lemma sifted_cover (flip : Bool) {i j : ℕ} (hi : 40000 ≤ i) (hij : i ≤ j) :
    boxPairs flip i j ⊆ choices.biUnion
      (fun a => sifted flip a.1 i j a.2) := by
  intro w hw
  have hw' := hw
  rw [boxPairs,mem_filter] at hw'
  rw [mem_product,mem_Ico,mem_Ico] at hw'
  have h₅ := hw'.1.1.1
  have h₆ := hw'.1.1.2
  have hu := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^i) h₅
  have hv := hw'.1.2.1
  have ht := (threshold_le hij).trans_lt (prime_size hi hij hu hv)
  obtain ⟨hq,sg,hsg⟩ := orient_pass hw'.2 ht
  obtain ⟨t,h₇,h₈⟩ := shifts hi hij hu h₆ hv hq
  rw [mem_biUnion]
  refine ⟨(sg,t),?_,?_⟩
  · rw [choices,mem_product]
    exact ⟨mem_univ _,h₇⟩
  · rw [sifted,mem_filter]
    exact ⟨hw,hsg,h₈⟩

end
end MooreDensity

