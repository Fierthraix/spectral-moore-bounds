module

public import TailArtin

/-!
# A sharper uniform upper density for fixed square-divisor thresholds

The large-divisor sieve error vanishes when we send a second cutoff
to infinity. For the finite range use the prime number theorem for
each progression separately, then sum their densities using Euler's
totient product and the elementary Artin product lower bound.
-/

@[expose] public section
noncomputable section
namespace MooreDensity

open Finset Filter Asymptotics Real
open scoped Classical Topology

private def corr (p : ℕ) : ℝ := 1/((p:ℝ)*(p-1))

private theorem corr_pos {p : ℕ} (hp : p.Prime) : 0 ≤ corr p ∧ corr p ≤ 1 := by
  have h : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have h' : 0 < (p:ℝ)-1 := by linarith
  unfold corr
  exact ⟨by positivity,div_le_one_of_le₀ (by nlinarith) (by positivity)⟩

private theorem dual_product {N : ℕ} (hN : 3 ≤ N) :
    (∏ p ∈ N.primesLE, (1+corr p)) ≤ 2 := by
  have hs : N.primesLE = insert 2 (artinPrimes N) := by
    ext p
    rw [mem_insert,artinPrimes,mem_filter,Nat.mem_primesLE]
    constructor
    · rintro ⟨hl,hp⟩
      have := hp.two_le
      exact or_iff_not_imp_left.mpr fun h => ⟨⟨hl,hp⟩,by omega⟩
    · rintro (rfl|⟨h,-⟩)
      · exact ⟨by omega,Nat.prime_two⟩
      · exact h
  have he : ∏ p ∈ N.primesLE, (1-corr p) = artinPartial N := by
    rw [hs,prod_insert (by simp [artinPrimes]),artinPartial]
    congr 1
    norm_num [corr]
  have h0 : 37/100 < artinPartial N := artin_lower.trans_le
    (artin_antitone.le_of_tendsto artin_limit N)
  apply le_of_mul_le_mul_right _ (show 0 < artinPartial N by linarith)
  have ht : ({2,3} : Finset ℕ) ⊆ N.primesLE := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩
    · exact Nat.mem_primesLE.mpr ⟨hN,by decide⟩
  calc
    _ = ∏ p ∈ N.primesLE, ((1+corr p)*(1-corr p)) := by rw [prod_mul_distrib,he]
    _ ≤ ∏ p ∈ ({2,3} : Finset ℕ), ((1+corr p)*(1-corr p)) := by
      apply prod_le_prod_of_subset_of_le_one₀ ht
      · intro p hp
        obtain ⟨h,h'⟩ := corr_pos (Nat.mem_primesLE.mp hp).2
        exact mul_nonneg (by linarith) (by linarith)
      · intro p _ _
        nlinarith [sq_nonneg (corr p)]
    _ ≤ _ := by norm_num [corr]; linarith

private def multWeight (s : Finset ℕ) : ℝ :=
  ∏ p ∈ s, 1 / ((p:ℝ)-1)

private theorem inv_totient (d : ℕ) :
    ((d^2).totient:ℝ)⁻¹ =
      (∑ s ∈ d.primeFactors.powerset, multWeight s) * (1/(d:ℝ)^2) := by
  have hn : ((d^2).totient:ℝ) = (d:ℝ)^2 * ∏ p ∈ d.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have h := congrArg (fun t : ℚ => (t:ℝ)) (Nat.totient_eq_mul_prod_factors (d^2))
    rw [Nat.primeFactors_pow _ (by decide : 2≠0)] at h
    push_cast at h
    exact h
  unfold multWeight
  rw [hn,mul_inv,← prod_inv_distrib,← prod_one_add,mul_comm,one_div]
  congr 1
  apply prod_congr rfl
  intro p hp
  have h : 1 < (p:ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  have hp0 : 0 < (p:ℝ) := by linarith
  field_simp
  ring

private theorem shifted_modEq (m : ℕ) (hm : 0 < m) (q : ℕ) :
    q ≡ m-1 [MOD m] ↔ m ∣ q+1 := by
  have h0 : m ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  rw [← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    apply Nat.ModEq.trans _ h0
    simpa only [Nat.sub_add_cancel hm] using h.add_right 1
  · intro h
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel hm]
    exact h.trans h0.symm

/-- The exact relative density of primes with a fixed divisor of q+1. -/
theorem shifted_prime_ratio (m : ℕ) (hm : 0 < m) :
    Tendsto (fun X : ℕ => ((X.primesLE.filter (fun q => m ∣ q+1)).card:ℝ) / X.primeCounting)
      atTop (𝓝 (m.totient:ℝ)⁻¹) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hπ : Tendsto (fun X : ℕ => (X.primeCounting : ℝ) * log X / X) atTop (𝓝 1) := by
    have hne : ∀ᶠ x : ℝ in atTop, x / log x ≠ 0 := by
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact (div_pos (by linarith) (log_pos hx)).ne'
    apply (((isEquivalent_iff_tendsto_one hne).mp Nat.isEquivalent_primeCounting).comp
      tendsto_natCast_atTop_atTop).congr
    intro X
    simp only [Function.comp_apply,Pi.div_apply,Nat.floor_natCast,div_div_eq_mul_div]
  have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop
    ((Nat.coprime_self_sub_left hm).mpr (Nat.coprime_one_left m))).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := h.div hπ one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 1] with X hx
  have hlog := log_pos (show (1:ℝ) < X by exact_mod_cast hx)
  have he : ((Ioc 0 X).filter fun p => p.Prime ∧ p ≡ m-1 [MOD m]) =
      X.primesLE.filter (fun q => m ∣ q+1) := by
    ext q
    rw [mem_filter,mem_filter,mem_Ioc,Nat.mem_primesLE,shifted_modEq m hm]
    exact ⟨fun h => ⟨⟨h.1.2,h.2.1⟩,h.2.2⟩,
      fun h => ⟨⟨h.1.2.pos,h.1.1⟩,h.1.2,h.2⟩⟩
  simp only [Pi.div_apply,Function.comp_apply,Nat.floor_natCast,he]
  rw [mul_div_assoc _ (log X) (X:ℝ),mul_div_assoc _ (log X) (X:ℝ)]
  exact mul_div_mul_right _ _ (show log X / X ≠ 0 by positivity)

private theorem multiples_bound {a : ℕ} (ha : 0<a) (Y N : ℕ) :
    (∑ d ∈ Ioc Y N with a ∣ d, 1/(d:ℝ)^2) ≤ 2/((Y:ℝ)+1) * (1/(a:ℝ)) := by
  have h : (∑ d ∈ Ioc Y N with a ∣ d, 1/(d:ℝ)^2) ≤
      ∑ b ∈ Ioc (Y/a) N, (1/(a:ℝ)^2) * (1/(b:ℝ)^2) := by
    apply sum_le_sum_of_injOn (fun d => d/a)
    · intro d hd d' hd' hh
      exact (Nat.mul_div_cancel' (mem_filter.mp hd).2).symm.trans
        ((congrArg (a * ·) hh).trans (Nat.mul_div_cancel' (mem_filter.mp hd').2))
    · intro b hb
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
      obtain ⟨hi,ha'⟩ := mem_filter.mp hd
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
      refine mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul ha).mpr ?_, (Nat.div_le_self _ _).trans hu⟩
      rwa [Nat.div_mul_cancel ha']
    · intro d hd
      have he : (d:ℝ) = (a:ℝ) * ↑(d/a:ℕ) :=
        by exact_mod_cast (Nat.mul_div_cancel' (mem_filter.mp hd).2).symm
      rw [he,mul_pow,one_div,one_div,one_div,mul_inv]
    · intro b _ _
      positivity
  rw [← mul_sum] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (inverse_sq_tail (Y/a) N) (by positivity)).trans ?_)
  have he : (Y:ℝ)+1 ≤ (a:ℝ) * (↑(Y/a:ℕ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ Y ha)
  field_simp
  linarith

private theorem wt_nonneg {s : Finset ℕ} {N : ℕ} (hs : s ∈ N.primesLE.powerset) :
    0 ≤ multWeight s := by
  apply prod_nonneg
  intro p hp
  have h : 1 < (p:ℝ) := by
    exact_mod_cast (Nat.mem_primesLE.mp (mem_powerset.mp hs hp)).2.one_lt
  exact div_nonneg zero_le_one (sub_nonneg.mpr h.le)

private theorem inv_totient_le {N d : ℕ} (hd : d ≤ N) :
    ((d^2).totient:ℝ)⁻¹ ≤ ∑ s ∈ N.primesLE.powerset,
      (if (∏ p ∈ s, p) ∣ d then multWeight s * (1/(d:ℝ)^2) else 0) := by
  rw [inv_totient,sum_mul,← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro s hs
    have h := mem_powerset.mp hs
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, (prod_dvd_prod_of_subset _ _ id h).trans
      (Nat.prod_primeFactors_dvd _)⟩
    intro p hp
    obtain ⟨hp',hdiv,hn⟩ := Nat.mem_primeFactors.mp (h hp)
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv).trans hd,hp'⟩
  · intro s hs _
    exact mul_nonneg (wt_nonneg (mem_filter.mp hs).1) (by positivity)

private theorem one_set_bound {s : Finset ℕ} {N : ℕ} (hs : s ∈ N.primesLE.powerset)
    (Y : ℕ) :
    (∑ d ∈ Ioc Y N, if (∏ p ∈ s, p) ∣ d then multWeight s * (1/(d:ℝ)^2) else 0) ≤
      2/((Y:ℝ)+1) * ∏ p ∈ s, corr p := by
  rw [← sum_filter, ← mul_sum]
  have hp : 0 < ∏ p ∈ s, p := prod_pos fun p h =>
    (Nat.mem_primesLE.mp (mem_powerset.mp hs h)).2.pos
  apply (mul_le_mul_of_nonneg_left (multiples_bound hp Y N) (wt_nonneg hs)).trans
  refine le_of_eq ?_
  rw [mul_left_comm,Nat.cast_prod,multWeight]
  congr 1
  simp only [corr,one_div,← prod_inv_distrib,← prod_mul_distrib,mul_inv,mul_comm]

theorem square_totient_tail (Y N : ℕ) (hN : 3 ≤ N) :
    (∑ d ∈ Ioc Y N, ((d^2).totient:ℝ)⁻¹) ≤ 4/((Y:ℝ)+1) := by
  refine (sum_le_sum (fun d hd => inv_totient_le (mem_Ioc.mp hd).2)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (fun s hs => one_set_bound hs Y)).trans ?_
  rw [← mul_sum, ← prod_one_add]
  refine (mul_le_mul_of_nonneg_left (dual_product hN) (by positivity)).trans ?_
  exact le_of_eq (by ring)

private theorem count_split_bound (X Y N : ℕ) :
    ((squareTail X Y).card:ℝ) / X.primeCounting ≤
      (∑ d ∈ Ioc Y N, ((X.primesLE.filter (fun q => d^2 ∣ q+1)).card:ℝ) / X.primeCounting)
        + ((squareTail X N).card:ℝ) / X.primeCounting := by
  let f := fun d : ℕ => X.primesLE.filter (fun q => d^2 ∣ q+1)
  have hs : squareTail X Y ⊆ (Ioc Y N).biUnion f ∪ squareTail X N := by
    intro q hq
    obtain ⟨hx,hp,d,hd,hd'⟩ := mem_squareTail.mp hq
    rcases le_or_gt d N with h|h
    · exact mem_union.mpr (Or.inl (mem_biUnion.mpr
        ⟨d,mem_Ioc.mpr ⟨hd,h⟩,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hx,hp⟩,hd'⟩⟩))
    · exact mem_union.mpr (Or.inr (mem_squareTail.mpr ⟨hx,hp,d,h,hd'⟩))
  have h := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le
    le_rfl))
  rw [← sum_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h

private theorem large_part {X : ℕ} (hX : 1 < X) (N : ℕ) :
    ((squareTail X N).card:ℝ) / X.primeCounting ≤
      (576/((N:ℝ)+1) + 56/(eighthRoot X:ℝ)) / ((X.primeCounting:ℝ)*log X/X) := by
  have hl := log_pos (show (1:ℝ)<X by exact_mod_cast hX)
  have h := div_le_div_of_nonneg_right (square_tail_scaled hX N)
    (show (0:ℝ) ≤ (X.primeCounting:ℝ)*log X/X by positivity)
  rw [mul_div_assoc _ (log X) (X:ℝ),mul_div_assoc _ (log X) (X:ℝ),
    mul_div_mul_right _ _ (show log X / X ≠ 0 by positivity)] at h
  rw [mul_div_assoc _ (log X) (X:ℝ)]
  exact h

private theorem limsup_fixed (Y N : ℕ) (hN : 3 ≤ N) :
    limsup (fun X : ℕ => ((squareTail X Y).card:ℝ) / X.primeCounting) atTop ≤
      4/((Y:ℝ)+1) + 576/((N:ℝ)+1) := by
  have hπ : Tendsto (fun X : ℕ => (X.primeCounting : ℝ) * log X / X) atTop (𝓝 1) := by
    have hne : ∀ᶠ x : ℝ in atTop, x / log x ≠ 0 := by
      filter_upwards [eventually_gt_atTop 1] with x hx
      exact (div_pos (by linarith) (log_pos hx)).ne'
    apply (((isEquivalent_iff_tendsto_one hne).mp Nat.isEquivalent_primeCounting).comp
      tendsto_natCast_atTop_atTop).congr
    intro X
    simp only [Function.comp_apply,Pi.div_apply,Nat.floor_natCast,div_div_eq_mul_div]
  have hE : Tendsto (fun X : ℕ => (eighthRoot X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp eighth_tendsto
  have hlarge := ((tendsto_const_nhds (x:=576/((N:ℝ)+1))).add
    ((tendsto_const_nhds (x:=(56:ℝ))).div_atTop hE)).div hπ one_ne_zero
  rw [add_zero,div_one] at hlarge
  have hsmall := tendsto_finsetSum
    (f:=fun d X : ℕ => ((X.primesLE.filter (fun q => d^2 ∣ q+1)).card:ℝ) / X.primeCounting)
    (a:=fun d => ((d^2).totient:ℝ)⁻¹) (Ioc Y N)
    (fun d hd => shifted_prime_ratio (d^2) (pow_pos (Nat.zero_lt_of_lt (mem_Ioc.mp hd).1) _))
  have ht := hsmall.add hlarge
  have hb : IsBoundedUnder (· ≥ ·) atTop
      (fun X : ℕ => ((squareTail X Y).card:ℝ) / X.primeCounting) :=
    ⟨0,eventually_map.mpr (Eventually.of_forall fun X => by positivity)⟩
  apply le_trans _ (add_le_add (square_totient_tail Y N hN) le_rfl)
  rw [← ht.limsup_eq]
  apply limsup_le_limsup _ hb.isCoboundedUnder_le ht.isBoundedUnder_le
  filter_upwards [eventually_gt_atTop 1] with X hX
  exact (count_split_bound X Y N).trans (add_le_add le_rfl (large_part hX N))

/-- Upper relative density of prime predecessors q with some d > Y
such that d² divides q+1. The fixed threshold is independent of X. -/
theorem sharp_tail (Y : ℕ) :
    limsup (fun X : ℕ => ((squareTail X Y).card:ℝ) / X.primeCounting) atTop ≤
      4/((Y:ℝ)+1) := by
  have hn : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun N : ℕ => (N:ℝ))
      (fun N => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have h := (tendsto_const_nhds (x:=4/((Y:ℝ)+1))).add
    ((tendsto_const_nhds (x:=(576:ℝ))).div_atTop hn)
  rw [add_zero] at h
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop 3] with N hN
  exact limsup_fixed Y N hN

end MooreDensity
end
