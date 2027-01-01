module

public import TailDefs
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A lower bound on the mass for the progression d²v−1

A squarefree factorization of n splits the harmonic sum over n ≤ E into a
square factor, a divisor of d and a short product of primes coprime to d.
-/

@[expose] public section
namespace MooreDensity
open Finset Real
noncomputable section

theorem tail_recip_sq (E : ℕ) (hE : 0 < E) :
    (∑ r ∈ Icc 1 E, 1/(r:ℝ)^2) ≤ 2 - 1/(E:ℝ) := by
  induction E,hE using Nat.le_induction with
  | base => norm_num
  | succ E hE ih =>
    have hp : 0 < (E:ℝ) := by exact_mod_cast hE
    rw [sum_Icc_succ_top (by omega),Nat.cast_succ]
    apply le_trans (add_le_add ih (le_refl _))
    field_simp
    linarith

private abbrev Triple := ℕ × ℕ × Finset ℕ

private def triples (d E : ℕ) :=
  (Icc 1 E) ×ˢ (d.divisors ×ˢ shortSets (tailP d E) E)

private def evalTriple (t : Triple) : ℕ :=
  t.1^2 * (t.2.1 * ∏ p ∈ t.2.2, p)

private theorem cover (d E : ℕ) (hd : 0 < d) (n : ℕ) (hn : n ∈ Icc 1 E) :
    ∃ t ∈ triples d E, evalTriple t = n := by
  obtain ⟨hn1,hne⟩ := mem_Icc.mp hn
  obtain ⟨r,m,he,hs⟩ := exists_sq_mul_squarefree n
  let A := m.primeFactors.filter (fun p => p ∣ d)
  let B := m.primeFactors.filter (fun p => ¬p ∣ d)
  have ha : A ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨hm,hdp⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hm).1,hdp,hd.ne'⟩
  have had : (∏ p ∈ A, p) ∣ d := (prod_dvd_prod_of_subset A _ (fun p => p) ha).trans
    (Nat.prod_primeFactors_dvd d)
  have hab : (∏ p ∈ A, p) * (∏ p ∈ B, p) = m :=
    (prod_filter_mul_prod_filter_not _ (fun p => p ∣ d) (fun p => p)).trans
      (Nat.prod_primeFactors_of_squarefree hs)
  have hm : m ∣ n := by rw [← he]; exact dvd_mul_left _ _
  have hb : (∏ p ∈ B, p) ∣ n := dvd_trans (hab ▸ dvd_mul_left _ _) hm
  have hsub : B ⊆ tailP d E := by
    intro p hp
    obtain ⟨hpm,hpd⟩ := mem_filter.mp hp
    obtain ⟨hpp,hdp,_⟩ := Nat.mem_primeFactors.mp hpm
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd hn1 (hdp.trans hm)).trans hne,hpp⟩,hpd⟩
  have hr : r ∣ n := by
    rw [← he,pow_two]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos hr hn1
  refine ⟨(r, (∏ p ∈ A, p), B), mem_product.mpr ⟨mem_Icc.mpr ⟨hr1,
    (Nat.le_of_dvd hn1 hr).trans hne⟩,mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨had,hd.ne'⟩,
    mem_filter.mpr ⟨mem_powerset.mpr hsub,(Nat.le_of_dvd hn1 hb).trans hne⟩⟩⟩, ?_⟩
  exact (congrArg (r^2 * ·) hab).trans he

private theorem tail_score (d E : ℕ) (S : Finset ℕ) (hS : S ∈ shortSets (tailP d E) E) :
    1 / ((∏ p ∈ S, p : ℕ) : ℝ) ≤ score (fun p => 1/(p:ℝ)) S := by
  rw [one_div,Nat.cast_prod,← prod_inv_distrib,score]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro p hp
  have ht := mem_powerset.mp (mem_filter.mp hS).1 hp
  have hpp := (Nat.mem_primesLE.mp (mem_filter.mp ht).1).2
  have hu : 1 < (p:ℝ) := by exact_mod_cast hpp.one_lt
  have hp' : 0 < (p:ℝ) := by linarith
  rw [← one_div]
  have hpos : 0 < 1-1/(p:ℝ) := by field_simp; linarith
  exact le_div_self (by positivity) hpos (sub_le_self _ (by positivity))

private def tripleWeight (t : Triple) : ℝ :=
  (1 / (t.1:ℝ)^2) * ((1 / (t.2.1:ℝ)) * score (fun p => 1/(p:ℝ)) t.2.2)

private theorem weight_pos (d E : ℕ) (S : Finset ℕ) (hS : S ∈ shortSets (tailP d E) E) :
    0 ≤ score (fun p => 1/(p:ℝ)) S :=
  le_trans (by positivity) (tail_score d E S hS)

private theorem weight_bound (d E : ℕ) (t : Triple) (ht : t ∈ triples d E) :
    ((evalTriple t:ℕ):ℝ)⁻¹ ≤ tripleWeight t := by
  have hS := (mem_product.mp (mem_product.mp ht).2).2
  rw [evalTriple, Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,← one_div,
    ← one_div_mul_one_div,← one_div_mul_one_div,tripleWeight]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tail_score d E t.2.2 hS) (by positivity)) (by positivity)

/-- Uniform mass estimate, valid for all positive d and E. -/
theorem tail_mass (d E : ℕ) (hd : 0 < d) (hE : 0 < E) :
    log ((E:ℝ)+1) ≤ 2 * (∑ a ∈ d.divisors, 1/(a:ℝ)) * tailMass d E := by
  choose! f hf hfe using cover d E hd
  have hi : Set.InjOn f ↑(Icc 1 E) := fun i h j h' he =>
    (hfe i h).symm.trans ((congrArg evalTriple he).trans (hfe j h'))
  have hsub : (Icc 1 E).image f ⊆ triples d E := by
    intro t ht
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
    exact hf n hn
  have hma : 0 ≤ tailMass d E := sum_nonneg (weight_pos d E)
  have hlo := log_add_one_le_harmonic E
  rw [Nat.cast_succ, harmonic_eq_sum_Icc, Rat.cast_sum] at hlo
  simp only [Rat.cast_inv,Rat.cast_natCast] at hlo
  calc
    _ ≤ ∑ n ∈ Icc 1 E, (n:ℝ)⁻¹ := hlo
    _ ≤ ∑ t ∈ triples d E, tripleWeight t := by
      apply sum_le_sum_of_injOn f hi hsub
      · intro n hn
        simpa only [hfe n hn] using weight_bound d E (f n) (hf n hn)
      · intro t ht _
        have hS := (mem_product.mp (mem_product.mp ht).2).2
        exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (weight_pos d E t.2.2 hS))
    _ = (∑ r ∈ Icc 1 E, 1/(r:ℝ)^2) * ((∑ a ∈ d.divisors, 1/(a:ℝ)) * tailMass d E) := by
      simp only [triples, sum_product, tripleWeight,tailMass,weightMass,← mul_sum,← sum_mul]
    _ ≤ _ := by
      rw [mul_assoc (2:ℝ)]
      exact mul_le_mul_of_nonneg_right
        ((tail_recip_sq E hE).trans (sub_le_self _ (by positivity)))
        (mul_nonneg (sum_nonneg (fun _ _ => by positivity)) hma)

end
end MooreDensity

