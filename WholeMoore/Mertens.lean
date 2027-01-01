module

public import OddWeights
public import WeightMass
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Elementary finite prime product estimates

Counting the prime divisors of the integers up to n gives the logarithmic
moment. Truncating the squarefree Euler product at n⁴ gives one side of
the product estimate. Removing prime factors from a harmonic sum gives
the other side. No asymptotic prime-counting theorem is used.
-/

@[expose] public section
namespace MooreDensity
open Finset Real
noncomputable section

private theorem count_multiples (p n : ℕ) (hp : 0 < p) :
    n / p ≤ ((Icc 1 n).filter (fun i => p ∣ i)).card := by
  refine le_trans (b := (Icc 1 (n/p)).card) (by simp) ?_
  apply card_le_card_of_injOn (fun i => p*i)
  · intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp h₁,
      (Nat.mul_le_mul_left _ h₂).trans (Nat.mul_div_le n p)⟩, dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h

private theorem log_sum_divisors (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (i n : ℕ) (hi : i ∈ Icc 1 n) :
    (∑ p ∈ P, if p ∣ i then log p else 0) ≤ log n := by
  obtain ⟨hi1,hin⟩ := mem_Icc.mp hi
  have hQ : P.filter (fun p => p ∣ i) ⊆ i.primeFactors :=
    fun p hp => Nat.mem_primeFactors.mpr ⟨hP p (mem_filter.mp hp).1,(mem_filter.mp hp).2,
      by omega⟩
  have hpos (p) (hp : p ∈ i.primeFactors) : 0 < p := (Nat.mem_primeFactors.mp hp).1.pos
  rw [← sum_filter]
  apply le_trans (b := ∑ p ∈ i.primeFactors, log p)
  · exact sum_le_sum_of_subset_of_nonneg hQ
      (fun p hp _ => log_nonneg (by exact_mod_cast hpos p hp))
  · rw [← log_prod (fun p hp => Nat.cast_ne_zero.mpr (hpos p hp).ne'),← Nat.cast_prod]
    exact log_le_log (by exact_mod_cast prod_pos hpos)
      (by exact_mod_cast (Nat.le_of_dvd hi1 (Nat.prod_primeFactors_dvd i)).trans hin)

private theorem log_sum_nat (P : Finset ℕ) (n : ℕ) (hn : 1 ≤ n)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ n) :
    (∑ p ∈ P, log p / p) ≤ 2 * log n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hn'
  calc
    _ ≤ 2 * (∑ p ∈ P, ∑ i ∈ Icc 1 n, if p ∣ i then log p else 0) := by
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro p hp
      obtain ⟨hpp,hpn⟩ := hP p hp
      have hp' : 0 < (p:ℝ) := by exact_mod_cast hpp.pos
      have e : n ≤ 2 * ((Icc 1 n).filter (fun i => p ∣ i)).card * p := by
        have h := Nat.mul_le_mul_left p (count_multiples p n hpp.pos)
        have hpos := Nat.div_pos hpn hpp.pos
        have hge := Nat.mul_le_mul_left p hpos
        rw [Nat.mul_one] at hge
        have := Nat.div_add_mod n p
        have := Nat.mod_lt n hpp.pos
        rw [mul_assoc,mul_comm _ p]
        omega
      have e' : (n:ℝ) ≤ 2 * (((Icc 1 n).filter (fun i => p ∣ i)).card:ℝ) * (p:ℝ) :=
        by exact_mod_cast e
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right e' (log_nonneg
        (show 1 ≤ (p:ℝ) by exact_mod_cast hpp.pos))]
    _ ≤ 2 * (∑ _i ∈ Icc 1 n, log n) := by
      rw [sum_comm]
      exact mul_le_mul_of_nonneg_left (sum_le_sum
        (fun i hi => log_sum_divisors P (fun p hp => (hP p hp).1) i n hi)) (by norm_num)
    _ = _ := by simp [mul_left_comm]

theorem prime_log_sum (P : Finset ℕ) (y : ℝ) (hy : 1 ≤ y)
    (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ y) :
    (∑ p ∈ P, log p / p) ≤ 2 * log y := by
  have hn := Nat.floor_pos.mpr hy
  exact (log_sum_nat P ⌊y⌋₊ hn (fun p hp => ⟨(hP p hp).1,Nat.le_floor (hP p hp).2⟩)).trans
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (Nat.floor_le (by linarith : 0 ≤ y))) (by norm_num))

private def cutoffScore (p : ℕ) : ℝ := 1 / ((p:ℝ)+1)

private theorem score_reciprocal (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    score cutoffScore s = ((∏ p ∈ s, p : ℕ) : ℝ)⁻¹ := by
  rw [score, Nat.cast_prod, ← prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  have hp' : 0 < (p:ℝ) := by exact_mod_cast (hs p hp).pos
  unfold cutoffScore
  have h : 0 < 1 - 1/((p:ℝ)+1) := by field_simp; linarith
  field_simp
  ring_nf
  exact mul_inv_cancel₀ hp'.ne'

private theorem mass_le_harmonic (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (D : ℕ) :
    weightMass P cutoffScore D ≤ (harmonic D : ℝ) := by
  let f := fun s : Finset ℕ => ∏ p ∈ s, p
  have h (s) (hs : s ∈ shortSets P D) : ∀ p ∈ s, p.Prime :=
    fun p hp => hP p (mem_powerset.mp (mem_filter.mp hs).1 hp)
  have hi : Set.InjOn f ↑(shortSets P D) := by
    intro s hs t ht e
    exact (Nat.primeFactors_prod (h s hs)).symm.trans
      ((congrArg Nat.primeFactors e).trans (Nat.primeFactors_prod (h t ht)))
  have he : (shortSets P D).image f ⊆ Icc 1 D := by
    intro i hi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr ⟨prod_pos (fun p hp => (h s hs p hp).pos),(mem_filter.mp hs).2⟩
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity))
  rw [sum_image hi]
  exact le_of_eq (sum_congr rfl (fun s hs => score_reciprocal s (h s hs)))

private theorem plus_product (P : Finset ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ n) :
    (∏ p ∈ P, (1 + (p:ℝ)⁻¹)) ≤ 2 * (1 + 4*log n) := by
  have hprime (p) (hp : p ∈ P) := (hP p hp).1
  have hlt (p) (hp : p ∈ P) : cutoffScore p < 1 := by
    have hp' : 0 < (p:ℝ) := by exact_mod_cast (hprime p hp).pos
    unfold cutoffScore
    field_simp
    linarith
  have hlog : 2 * (∑ p ∈ P, cutoffScore p * log p) ≤ log (↑(n^4:ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
    have h : (∑ p ∈ P, cutoffScore p * log p) ≤ ∑ p ∈ P, log p / p := by
      apply sum_le_sum
      intro p hp
      have hp' : 0 < (p:ℝ) := by exact_mod_cast (hprime p hp).pos
      have hl : 0 ≤ log p := log_nonneg (by exact_mod_cast (hprime p hp).pos)
      unfold cutoffScore
      field_simp
      linarith
    linarith [log_sum_nat P n (by omega) hP]
  have tr := truncation hprime (fun p _ => by unfold cutoffScore; positivity) hlt
    (show 1 < n^4 by exact one_lt_pow₀ (by omega) (by decide)) hlog
  rw [prod_one_add]
  refine le_trans ?_ ((tr.trans (mul_le_mul_of_nonneg_left
    (mass_le_harmonic P hprime (n^4)) (by norm_num))).trans ?_)
  · apply le_of_eq
    refine sum_congr rfl (fun s hs => ?_)
    rw [score_reciprocal s (fun p hp => hprime p (mem_powerset.mp hs hp)),
      Nat.cast_prod, prod_inv_distrib]
  · have hu := harmonic_le_one_add_log (n^4)
    rw [Nat.cast_pow, Real.log_pow] at hu
    norm_num at hu
    exact mul_le_mul_of_nonneg_left hu (by norm_num)

theorem mertens_lower (P : Finset ℕ) (y : ℝ) (hy : 2 ≤ y)
    (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ y) :
    1/(24*log y) ≤ ∏ p ∈ P, (1 - 1/(p:ℝ)) := by
  have hn : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy)
  have hlt : 0 < (⌊y⌋₊:ℝ) := by exact_mod_cast (show 0 < ⌊y⌋₊ by omega)
  have hlog : 1/2 ≤ log y := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    linarith [log_le_log (by norm_num : (0:ℝ)<2) hy]
  have hupper : (∏ p ∈ P, (1+(p:ℝ)⁻¹)) ≤ 12*log y := by
    have hu := plus_product P ⌊y⌋₊ hn (fun p hp => ⟨(hP p hp).1,Nat.le_floor (hP p hp).2⟩)
    linarith [log_le_log hlt (Nat.floor_le (by linarith : 0 ≤ y))]
  have hpos : 0 ≤ ∏ p ∈ P, (1-1/(p:ℝ)) := by
    apply prod_nonneg
    intro p hp
    have h : 1 ≤ (p:ℝ) := by exact_mod_cast (hP p hp).1.pos
    have h' : 0 < (p:ℝ) := by linarith
    field_simp
    linarith
  have ht := prod_square_correction P (fun p hp => (hP p hp).1.two_le)
  have h := mul_le_mul_of_nonneg_right hupper hpos
  rw [← prod_mul_distrib] at h
  have he : (∏ p ∈ P, (1+(p:ℝ)⁻¹) * (1-1/(p:ℝ))) = ∏ p ∈ P, (1-1/(p:ℝ)^2) := by
    refine prod_congr rfl (fun p _ => ?_)
    rw [one_div, one_div, ← inv_pow]
    ring
  rw [he] at h
  apply (div_le_iff₀ (by linarith : 0 < 24 * log y)).mpr
  linarith



private def supported (P : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun i => i.primeFactors ⊆ P)

private def reciprocalSum (S : Finset ℕ) : ℝ := ∑ i ∈ S, (i:ℝ)⁻¹

private theorem smooth_step (P : Finset ℕ) (p n : ℕ) (hp : p.Prime) :
    reciprocalSum (supported (insert p P) n) * (1 - 1/(p:ℝ)) ≤
      reciprocalSum (supported P n) := by
  let S := supported (insert p P) n
  let T := S.filter (fun i => p ∣ i)
  let U := S.filter (fun i => ¬p ∣ i)
  have hU : U ⊆ supported P n := by
    intro i hi
    obtain ⟨h,hnd⟩ := mem_filter.mp hi
    obtain ⟨hin,hfac⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨hin, fun r hr => ?_⟩
    rcases mem_insert.mp (hfac hr) with rfl | he
    · exact False.elim (hnd (Nat.mem_primeFactors.mp hr).2.1)
    · exact he
  have hT : (T.image (fun i => i / p)) ⊆ S := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨h,hd⟩ := mem_filter.mp hi
    obtain ⟨hin,hfac⟩ := mem_filter.mp h
    obtain ⟨hi1,hin⟩ := mem_Icc.mp hin
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hi1 hd) hp.pos,
      (Nat.div_le_self _ _).trans hin⟩,
      (Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) (by omega)).trans hfac⟩
  have hi : Set.InjOn (fun i => i / p) ↑T := by
    intro i hi j hj h
    exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
      ((congrArg (p * ·) h).trans (Nat.mul_div_cancel' (mem_filter.mp hj).2))
  have hu : reciprocalSum U ≤ reciprocalSum (supported P n) :=
    sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => by positivity)
  have ht : reciprocalSum T ≤ reciprocalSum S * (1 / (p:ℝ)) := by
    have hw : reciprocalSum (T.image (fun i => i / p)) ≤ reciprocalSum S :=
      sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_right hw (by positivity))
    rw [reciprocalSum, reciprocalSum, sum_image hi, sum_mul]
    apply le_of_eq
    refine sum_congr rfl (fun i hi => ?_)
    have hf : (p:ℝ) * (↑(i/p:ℕ):ℝ) = i := by
      exact_mod_cast Nat.mul_div_cancel' (mem_filter.mp hi).2
    rw [one_div, ← mul_inv_rev, hf]
  have hs : reciprocalSum T + reciprocalSum U = reciprocalSum S :=
    sum_filter_add_sum_filter_not S (fun i => p ∣ i) _
  change reciprocalSum S * _ ≤ _
  linarith

private theorem harmonicEuler (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    reciprocalSum (supported P n) * (∏ p ∈ P, (1-1/(p:ℝ))) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty =>
    rw [prod_empty,mul_one]
    have ht : supported ∅ n ⊆ ({1} : Finset ℕ) := by
      intro i hi
      obtain ⟨hin,hfac⟩ := mem_filter.mp hi
      have hi1 := (mem_Icc.mp hin).1
      by_contra h
      have hi2 : i ≠ 1 := by simpa using h
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hi2
      exact notMem_empty p (hfac (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))
    apply le_trans (b := reciprocalSum {1})
    · exact sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity)
    · simp [reciprocalSum]
  | @insert p P hp ih =>
    have hQ (q) (hq : q ∈ P) := hP q (mem_insert_of_mem hq)
    have hpos : 0 ≤ ∏ q ∈ P, (1-1/(q:ℝ)) := by
      apply prod_nonneg
      intro q hq
      have h : 1 ≤ (q:ℝ) := by exact_mod_cast (hQ q hq).pos
      have h' : 0 < (q:ℝ) := by linarith
      field_simp
      linarith
    rw [prod_insert hp,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (smooth_step P p n
      (hP p (mem_insert_self _ _))) hpos).trans (ih hQ)

theorem mertens_upper (P : Finset ℕ) (y : ℝ) (hy : 1 < y)
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p)
    (hfull : ∀ p : ℕ, p.Prime → 5 ≤ p → (p:ℝ) ≤ y → p ∈ P) :
    (∏ p ∈ P, (1 - 1/(p:ℝ))) ≤ 3/log y := by
  let Q := insert 2 (insert 3 P)
  have hQ (p) (hp : p ∈ Q) : p.Prime := by
    rcases mem_insert.mp hp with rfl|h
    · decide
    rcases mem_insert.mp h with rfl|h
    · decide
    exact (hP p h).1
  have hy0 : 0 ≤ y := by linarith
  have hsup : supported Q ⌊y⌋₊ = Icc 1 ⌊y⌋₊ := by
    apply filter_true_of_mem
    intro i hi p hp
    obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    rcases lt_or_ge p 5 with hlt|hle
    · have := hpp.two_le
      have : p ≠ 4 := by rintro rfl; revert hpp; decide
      simp only [Q,mem_insert]
      omega
    · exact mem_insert_of_mem (mem_insert_of_mem
        (hfull p hpp hle (le_trans (by exact_mod_cast (Nat.le_of_dvd h1 hd).trans h2)
          (Nat.floor_le hy0))))
  have h2 : 2 ∉ insert 3 P := by
    simp only [mem_insert]
    rintro (h|h)
    · contradiction
    · exact (by decide : ¬ 5 ≤ 2) (hP 2 h).2
  have h3 : 3 ∉ P := fun h => (by decide : ¬ 5 ≤ 3) (hP 3 h).2
  have hh : reciprocalSum (supported Q ⌊y⌋₊) = (harmonic ⌊y⌋₊:ℝ) := by
    rw [hsup,reciprocalSum,harmonic_eq_sum_Icc,Rat.cast_sum]
    simp
  have hpos : 0 ≤ ∏ p ∈ Q, (1 - 1/(p:ℝ)) := by
    apply prod_nonneg
    intro p hp
    have h : 1 ≤ (p:ℝ) := by exact_mod_cast (hQ p hp).pos
    have h' : 0 < (p:ℝ) := by linarith
    field_simp
    linarith
  have hb := harmonicEuler Q hQ ⌊y⌋₊
  rw [hh] at hb
  have hu := (mul_le_mul_of_nonneg_right (log_le_harmonic_floor y hy0) hpos).trans hb
  unfold Q at hu
  rw [prod_insert h2,prod_insert h3] at hu
  norm_num at hu
  apply (le_div_iff₀ (log_pos hy)).mpr
  simp only [one_div]
  linarith

end
end MooreDensity

