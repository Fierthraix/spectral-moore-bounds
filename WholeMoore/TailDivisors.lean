module

public import TailDefs

/-!
# A uniform reciprocal-divisor tail

Writing d = ab, a|d, turns the sum into a double sum. Telescoping
the b sum before the a sum saves a full factor of the cutoff.
-/

@[expose] public section
noncomputable section
namespace MooreDensity

open Finset Filter Asymptotics Real
open scoped Classical Topology

theorem inverse_sq_tail (Y N : ℕ) :
    (∑ n ∈ Ioc Y N, 1/(n:ℝ)^2) ≤ 2/((Y:ℝ)+1) := by
  by_cases h : Y ≤ N
  · have hi : Ioc Y N = Ico (Y+1) (N+1) := by
      ext n
      rw [mem_Ico,mem_Ioc]
      omega
    rw [hi]
    let f (n : ℕ) := -(2:ℝ) / n
    calc
      _ ≤ ∑ n ∈ Ico (Y+1) (N+1), (f (n+1) - f n) := by
        apply sum_le_sum
        intro n hn
        have hn' : 1 ≤ n := by have := mem_Ico.mp hn; omega
        have hn'' : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
        have hpos : 0 < (n:ℝ) := by linarith
        unfold f
        rw [Nat.cast_add,Nat.cast_one]
        field_simp
        linarith
      _ = f (N+1) - f (Y+1) := sum_Ico_sub f (by omega)
      _ ≤ 2/((Y:ℝ)+1) := by
        unfold f
        push_cast
        rw [neg_div,neg_div,sub_neg_eq_add]
        exact add_le_of_nonpos_left (by simp only [neg_nonpos]; positivity)
  · rw [Ioc_eq_empty_of_le (le_of_not_ge h),sum_empty]
    positivity

private theorem inner_tail {a : ℕ} (ha : 0 < a) (Y N : ℕ) :
    (∑ b ∈ Ioc (Y/a) N, 1/(a:ℝ)^3 * (1/(b:ℝ)^2)) ≤
      (2/((Y:ℝ)+1)) * (1/(a:ℝ)^2) := by
  rw [← mul_sum]
  have he : (Y:ℝ)+1 ≤ (a:ℝ) * (↑(Y/a:ℕ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ Y ha)
  refine (mul_le_mul_of_nonneg_left (inverse_sq_tail (Y/a) N)
    (show (0:ℝ) ≤ 1/(a:ℝ)^3 by positivity)).trans ?_
  field_simp
  linarith

private theorem tail_reindex (Y N : ℕ) :
    (∑ d ∈ Ioc Y N, (∑ a ∈ d.divisors, 1/(a:ℝ)) / (d:ℝ)^2) ≤
    ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc (Y/a) N, 1/(a:ℝ)^3 * (1/(b:ℝ)^2) := by
  let S := (Ioc Y N).sigma (fun d => d.divisors)
  let T := (Ioc 0 N).sigma (fun a => Ioc (Y/a) N)
  let f (w : Σ _ : ℕ, ℕ) := 1/(w.2:ℝ) / (w.1:ℝ)^2
  let g (w : Σ _ : ℕ, ℕ) := 1/(w.1:ℝ)^3 * (1/(w.2:ℝ)^2)
  let e (w : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨w.2,w.1/w.2⟩
  have h : ∑ w ∈ S, f w ≤ ∑ w ∈ T, g w := by
    apply sum_le_sum_of_injOn e
    · rintro ⟨d,a⟩ h ⟨d',a'⟩ h' he
      obtain ⟨ha,hq⟩ : a=a' ∧ d/a=d'/a' :=
        ⟨congrArg Sigma.fst he,congrArg (fun w : Σ _ : ℕ, ℕ => w.2) he⟩
      subst a'
      have hd := (Nat.mem_divisors.mp (mem_sigma.mp h).2).1
      have hd' := (Nat.mem_divisors.mp (mem_sigma.mp h').2).1
      have hd₁ := Nat.mul_div_cancel' hd
      rw [hq,Nat.mul_div_cancel' hd'] at hd₁
      change d'=d at hd₁
      subst d'
      rfl
    · intro v hv
      obtain ⟨⟨d,a⟩,hw,rfl⟩ := mem_image.mp hv
      obtain ⟨hh,hd⟩ := mem_sigma.mp hw
      obtain ⟨h1,h2⟩ := mem_Ioc.mp hh
      have hd' : a ∣ d := (Nat.mem_divisors.mp hd).1
      have hpos : 0 < d := Nat.zero_lt_of_lt h1
      have ha := Nat.pos_of_dvd_of_pos hd' hpos
      refine mem_sigma.mpr ⟨mem_Ioc.mpr ⟨ha,(Nat.le_of_dvd hpos hd').trans h2⟩,
        mem_Ioc.mpr ⟨?_,(Nat.div_le_self _ _).trans h2⟩⟩
      apply (Nat.div_lt_iff_lt_mul ha).mpr
      rwa [Nat.div_mul_cancel hd']
    · rintro ⟨d,a⟩ h
      have hd : a ∣ d := (Nat.mem_divisors.mp (mem_sigma.mp h).2).1
      have he : (d:ℝ) = (a:ℝ) * ↑(d/a:ℕ) := by exact_mod_cast (Nat.mul_div_cancel' hd).symm
      change 1/(a:ℝ) / (d:ℝ)^2 ≤ 1/(a:ℝ)^3 * (1/↑(d/a:ℕ)^2)
      apply le_of_eq
      rw [he,mul_pow]
      simp only [div_eq_mul_inv,mul_inv,← inv_pow]
      ring
    · intro v _ _
      unfold g; positivity
  simpa only [S,T,f,g,sum_sigma,div_eq_mul_inv,sum_mul] using h

theorem divisor_tail (Y N : ℕ) :
    (∑ d ∈ Ioc Y N, (∑ a ∈ d.divisors, 1/(a:ℝ)) / (d:ℝ)^2) ≤ 4/((Y:ℝ)+1) := by
  refine (tail_reindex Y N).trans ?_
  refine (sum_le_sum (fun a ha => inner_tail (mem_Ioc.mp ha).1 Y N)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (inverse_sq_tail 0 N) (by positivity)).trans ?_
  push_cast
  exact le_of_eq (by ring)

end MooreDensity
end
