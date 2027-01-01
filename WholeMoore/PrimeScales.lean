module

public import Scales
public import LargePrimes
public import Rectangle
public import Admissible

/-!
# Bounds on both sieving ranges
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open Finset

lemma small_mem {i p : ℕ} : p ∈ smallP i ↔ p ≤ threshold i ∧ p.Prime ∧ 5 ≤ p := by
  simp [smallP]

lemma large_mem {i j p : ℕ} (hp : p ∈ largeP i j) :
    p ∈ smallP j ∧ threshold i < p := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hp
  exact ⟨h, lt_of_not_ge fun hle => h' (small_mem.mpr ⟨hle, (small_mem.mp h).2⟩)⟩

lemma second_sieve (i j t : ℕ) :
    Large (largeP i j) (fun p => 1/(p:ℝ)) (bigB t) := by
  have H (p) (h : p ∈ largeP i j) := (small_mem.mp (large_mem h).1).2
  refine ⟨fun p h => (H p h).1, ?_, fun p _ u v => bigB_bit t u p v,
    fun p _ u v v' => bigB_per t u p v v', ?_⟩
  · intro p hp
    have h : (2:ℝ) ≤ p := by exact_mod_cast (H p hp).1.two_le
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) h⟩
  · intro p hp u
    exact bigB_mean t u p (H p hp).1 (by have := (H p hp).2; omega)

lemma threshold_le {i j : ℕ} (h : i ≤ j) : threshold i ≤ threshold j :=
  Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right h)

lemma prime_size {i j u v : ℕ} (hi : 40000 ≤ i) (hij : i ≤ j)
    (hu : 0 < u) (hv : 2^j ≤ v) :
    threshold j < 2*u*v-1 := by
  have h : threshold j < 2^j := Nat.pow_lt_pow_right (by decide) (by omega)
  have h' := Nat.mul_le_mul_right v (show 2 ≤ 2*u by omega)
  omega

set_option exponentiation.threshold 4010 in
lemma shifts {i j u v : ℕ} (hi : 40000 ≤ i) (hij : i ≤ j)
    (hu : 0 < u) (hU : u < 2^(i+1)) (hv : 2^j ≤ v) (hq : (2*u*v-1).Prime) :
    ∃ t ∈ range 4001, ∀ p ∈ largeP i j, bigB t u v p = 0 := by
  apply bigB_cover _ hu hU hq
  intro p hp
  obtain ⟨h,h'⟩ := large_mem hp
  obtain ⟨hpj,hpp,_⟩ := small_mem.mp h
  refine ⟨hpp, ?_, ?_, hpj.trans_lt (prime_size hi hij hu hv)⟩
  · have ht : 2^20 ≤ threshold i := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · calc
      2^(i+1) ≤ 2^(i/2000*4000) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ p^4000 := by
        rw [pow_mul]
        have hx : 2^(i/2000) ≤ p := h'.le
        exact Nat.pow_le_pow_left hx 4000

end
end MooreDensity

