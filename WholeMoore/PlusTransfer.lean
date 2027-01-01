module

public import SparseTransfer

/-!
# Passing from even and odd m to all prime predecessors

For even m the progression is 3 modulo 4. Combining the two
progressions and the single prime 2 gives a transfer for all primes.
-/

@[expose] public section
noncomputable section
namespace MooreDensity
open Finset Filter Asymptotics Boundary
open scoped Classical Topology

def plusPrimeExceptions (F : ℕ → Prop) (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun q => q.Prime ∧ q%4=3 ∧ ¬F (q+1)

def plusPrimeSuccesses (F : ℕ → Prop) (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun q => q.Prime ∧ q%4=3 ∧ F (q+1)

theorem mem_plusPrimeExceptions {F : ℕ → Prop} {X q : ℕ} :
    q ∈ plusPrimeExceptions F X ↔ 1 ≤ q ∧ q ≤ X ∧ q.Prime ∧ q%4=3 ∧ ¬F (q+1) := by
  rw [plusPrimeExceptions,mem_filter,mem_Icc,and_assoc]

theorem mem_plusPrimeSuccesses {F : ℕ → Prop} {X q : ℕ} :
    q ∈ plusPrimeSuccesses F X ↔ 1 ≤ q ∧ q ≤ X ∧ q.Prime ∧ q%4=3 ∧ F (q+1) := by
  rw [plusPrimeSuccesses,mem_filter,mem_Icc,and_assoc]

private theorem plus_prime_le (F : ℕ → Prop) (X : ℕ) :
    (plusPrimeExceptions F X).card ≤ (selected (fun m => Even m ∧ ¬F (2*m)) X).card := by
  apply card_le_card_of_injOn (fun q => (q+1)/2)
  · intro q hq
    obtain ⟨h1,hu,hp,hm,hn⟩ := mem_plusPrimeExceptions.mp hq
    apply mem_selected.mpr
    change (q+1)/2 ∈ Icc 1 X ∧ (2*((q+1)/2)-1).Prime ∧ Even ((q+1)/2) ∧ ¬F (2*((q+1)/2))
    rw [show 2*((q+1)/2) = q+1 by omega,Nat.add_sub_cancel]
    exact ⟨mem_Icc.mpr (by omega),hp,Nat.even_iff.mpr (by omega),hn⟩
  · intro p hp q hq h
    change (p+1)/2 = (q+1)/2 at h
    have := (mem_plusPrimeExceptions.mp hp).2.2.2.1
    have := (mem_plusPrimeExceptions.mp hq).2.2.2.1
    omega

theorem plus_prime_little {F : ℕ → Prop} (h : Sparse (fun m => Even m ∧ ¬F (2*m))) :
    (fun X : ℕ => ((plusPrimeExceptions F X).card : ℝ)) =o[atTop]
    (fun X : ℕ => (X:ℝ) / Real.log X) := by
  refine isLittleO_iff.mpr (fun ε hε => ?_)
  filter_upwards [h.bound hε] with X hx
  rw [Real.norm_of_nonneg (by positivity)] at hx ⊢
  exact (Nat.cast_le.mpr (plus_prime_le F X)).trans hx

private theorem count_split (F : ℕ → Prop) (X : ℕ) :
    (plusPrimeSuccesses F X).card + (plusPrimeExceptions F X).card =
      ((Ioc 0 X).filter fun q => q.Prime ∧ q ≡ 3 [MOD 4]).card := by
  have hd : Disjoint (plusPrimeSuccesses F X) (plusPrimeExceptions F X) := by
    rw [Finset.disjoint_left]
    intro q h h'
    exact (mem_plusPrimeExceptions.mp h').2.2.2.2 (mem_plusPrimeSuccesses.mp h).2.2.2.2
  rw [← card_union_of_disjoint hd]
  apply congrArg card
  ext q
  rw [mem_union,mem_plusPrimeSuccesses,mem_plusPrimeExceptions,mem_filter,mem_Ioc]
  change (1 ≤ q ∧ q ≤ X ∧ q.Prime ∧ q%4=3 ∧ F (q+1)) ∨
    (1 ≤ q ∧ q ≤ X ∧ q.Prime ∧ q%4=3 ∧ ¬F (q+1)) ↔
      (0 < q ∧ q ≤ X) ∧ q.Prime ∧ q%4=3
  grind

/-- Normalized prime count for the successful part of the progression. -/
theorem plus_prime_half {F : ℕ → Prop} (h : Sparse (fun m => Even m ∧ ¬F (2*m))) :
    Tendsto (fun X : ℕ => ((plusPrimeSuccesses F X).card : ℝ) * Real.log X / X)
      atTop (𝓝 (1/2)) := by
  have h₁ := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop
    (by decide : Nat.Coprime 3 4)).comp tendsto_natCast_atTop_atTop
  have h₂ := (plus_prime_little h).tendsto_div_nhds_zero
  have ht := h₁.sub h₂
  have h4 : Nat.totient 4 = 2 := by
    rw [show 4=2^2 by decide,Nat.totient_prime_pow Nat.prime_two (by decide)]
    decide
  rw [sub_zero,h4,Nat.cast_ofNat,← one_div] at ht
  apply ht.congr
  intro X
  simp only [Function.comp_apply,Nat.floor_natCast,← count_split F X,Nat.cast_add,
    div_div_eq_mul_div,add_mul,add_div,add_sub_cancel_right]

/-- Almost all prime predecessors 3 modulo 4 give successful degrees. -/
theorem plus_prime_progression_ratio {F : ℕ → Prop} (h : Sparse (fun m => Even m ∧ ¬F (2*m))) :
    Tendsto (fun X : ℕ => ((plusPrimeSuccesses F X).card : ℝ) /
      ((X.primesLE.filter (fun q => q%4=3)).card:ℝ)) atTop (𝓝 1) := by
  have htrue : Sparse (fun m => Even m ∧ ¬True) := by
    unfold Sparse
    have he (X : ℕ) : selected (fun m => Even m ∧ ¬True) X = ∅ := by
      ext q; simp [selected]
    simp only [he,card_empty,Nat.cast_zero]
    exact isLittleO_zero _ _
  have he (X : ℕ) : plusPrimeSuccesses (fun _ => True) X = X.primesLE.filter (fun q => q%4=3) := by
    ext q
    rw [mem_plusPrimeSuccesses,mem_filter,Nat.mem_primesLE]
    exact ⟨fun hh => ⟨⟨hh.2.1,hh.2.2.1⟩,hh.2.2.2.1⟩,
      fun hh => ⟨hh.1.2.one_le,hh.1.1,hh.1.2,hh.2,trivial⟩⟩
  have h0 : (1:ℝ)/2 ≠ 0 := by norm_num
  have ht := (plus_prime_half h).div (plus_prime_half (F:=fun _ => True) htrue) h0
  rw [div_self h0] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1] with X hx
  have hlog := Real.log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  rw [Pi.div_apply,he,mul_div_assoc _ (Real.log X) (X:ℝ),mul_div_assoc _ (Real.log X) (X:ℝ)]
  exact mul_div_mul_right _ _ (show Real.log X / X ≠ 0 by positivity)

/-- All prime predecessors where F fails, including 2 if necessary. -/
def allPrimeExceptions (F : ℕ → Prop) (X : ℕ) : Finset ℕ :=
  X.primesLE.filter fun q => ¬F (q+1)

theorem mem_allPrimeExceptions {F : ℕ → Prop} {q X : ℕ} :
    q ∈ allPrimeExceptions F X ↔ q ≤ X ∧ q.Prime ∧ ¬F (q+1) := by
  rw [allPrimeExceptions,mem_filter,Nat.mem_primesLE,and_assoc]

private theorem all_prime_le (F : ℕ → Prop) (X : ℕ) :
    (allPrimeExceptions F X).card ≤
      (primeExceptions F X).card + (plusPrimeExceptions F X).card + 1 := by
  have hs : allPrimeExceptions F X ⊆
      primeExceptions F X ∪ plusPrimeExceptions F X ∪ {2} := by
    intro q h
    obtain ⟨hu,hp,hn⟩ := mem_allPrimeExceptions.mp h
    rw [mem_union,mem_union,mem_singleton]
    rcases hp.eq_two_or_odd with h|h
    · exact Or.inr h
    left
    rcases show q%4=1 ∨ q%4=3 by omega with hm|hm
    · exact Or.inl (mem_primeExceptions.mpr ⟨hp.one_le,hu,hp,hm,hn⟩)
    · exact Or.inr (mem_plusPrimeExceptions.mpr ⟨hp.one_le,hu,hp,hm,hn⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (by simp)))

theorem all_prime_little {F : ℕ → Prop}
    (ho : Sparse (fun m => Odd m ∧ ¬F (2*m))) (he : Sparse (fun m => Even m ∧ ¬F (2*m))) :
    (fun X : ℕ => ((allPrimeExceptions F X).card : ℝ)) =o[atTop]
      (fun X : ℕ => (X:ℝ)/Real.log X) := by
  have hc : (fun _ : ℕ => (1:ℝ)) =o[atTop] (fun X : ℕ => (X:ℝ)/Real.log X) := by
    apply (isLittleO_iff_tendsto' ?_).mpr
    · simpa only [Function.comp_def,id_eq,one_div_div] using
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    · filter_upwards [eventually_gt_atTop 1] with X hx
      have hl := Real.log_pos (show (1:ℝ)<X by exact_mod_cast hx)
      exact fun h => ((div_pos (by positivity : 0 < (X:ℝ)) hl).ne' h).elim
  have hh := ((prime_little ho).add (plus_prime_little he)).add hc
  refine isLittleO_iff.mpr (fun ε hε => ?_)
  filter_upwards [hh.bound hε] with X hx
  rw [Real.norm_of_nonneg (by positivity)] at hx ⊢
  apply le_trans _ hx
  exact_mod_cast all_prime_le F X

/-- The successful proportion among all prime predecessors tends to one. -/
theorem all_prime_ratio {F : ℕ → Prop}
    (ho : Sparse (fun m => Odd m ∧ ¬F (2*m))) (he : Sparse (fun m => Even m ∧ ¬F (2*m))) :
    Tendsto (fun X : ℕ => ((X.primesLE.filter (fun q => F (q+1))).card:ℝ) / X.primeCounting)
      atTop (𝓝 1) := by
  have hπ : (fun X : ℕ => (X:ℝ)/Real.log X) ~[atTop] (fun X : ℕ => (X.primeCounting:ℝ)) := by
    simpa only [Function.comp_def,Nat.floor_natCast] using
      Nat.isEquivalent_primeCounting.symm.comp_tendsto tendsto_natCast_atTop_atTop
  have ht := (all_prime_little ho he).trans_isEquivalent hπ
  have hl := tendsto_const_nhds (x:=(1:ℝ)) |>.sub ht.tendsto_div_nhds_zero
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_gt_atTop 0)] with X hx
  have hc : ((X.primesLE.filter (fun q => F (q+1))).card:ℝ) +
      ((allPrimeExceptions F X).card:ℝ) = X.primeCounting := by
    rw [allPrimeExceptions,← Nat.cast_add,card_filter_add_card_filter_not,
      Nat.primesLE_card_eq_primeCounting]
  have hx' : (X.primeCounting:ℝ) ≠ 0 := by positivity
  apply sub_eq_iff_eq_add.mpr
  rw [← add_div,hc,div_self hx']

end MooreDensity
end
