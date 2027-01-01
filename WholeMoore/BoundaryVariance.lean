module

public import BoundaryAP
public import Mathlib.Data.ZMod.Units

/-!
# Rare avoidance of first powers of primes in a progression

For a fixed progression of primes p and a fixed nonzero integer a,
the tests p ∥ n−a on primes n are pairwise independent in the limit.
Their finite sums have variance at most their mean. A second moment
bound proves the required zero density without growing the modulus
inside any application of the prime number theorem.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.Boundary
open Finset Filter Real
open scoped Topology

private def primes (X : ℕ) := (Ioc 0 (2*X)).filter Nat.Prime

private def Mean (f : ℕ → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun X : ℕ => (∑ n ∈ primes X, f n) * log (↑(2*X:ℕ)) / ↑(2*X:ℕ)) atTop (𝓝 c)

private theorem Mean.sub {f g : ℕ → ℝ} {c d : ℝ} (hf : Mean f c) (hg : Mean g d) :
    Mean (fun n => f n - g n) (c-d) := by
  unfold Mean at *
  simpa only [sum_sub_distrib,sub_mul,sub_div] using hf.sub hg

private theorem Mean.add {f g : ℕ → ℝ} {c d : ℝ} (hf : Mean f c) (hg : Mean g d) :
    Mean (fun n => f n + g n) (c+d) := by
  unfold Mean at *
  simpa only [sum_add_distrib,add_mul,add_div] using hf.add hg

private theorem Mean.mul {f : ℕ → ℝ} {c : ℝ} (hf : Mean f c) (d : ℝ) :
    Mean (fun n => d * f n) (d*c) := by
  unfold Mean at *
  simpa only [← mul_sum, mul_assoc, mul_div_assoc] using hf.const_mul d

private theorem Mean.sum {f : ℕ → ℕ → ℝ} {c : ℕ → ℝ} (S : Finset ℕ)
    (hf : ∀ i ∈ S, Mean (f i) (c i)) :
    Mean (fun n => ∑ i ∈ S, f i n) (∑ i ∈ S, c i) := by
  unfold Mean at *
  apply (tendsto_finsetSum S hf).congr
  intro X
  simp only [← sum_div, ← sum_mul]
  rw [sum_comm]

private def hit (a : ℤ) (d n : ℕ) : ℝ :=
  if d ∣ ((n:ℤ)-a).natAbs then 1 else 0

private theorem mean_hit {a : ℤ} {d : ℕ} [NeZero d] (ha : d.Coprime a.natAbs) :
    Mean (hit a d) (d.totient : ℝ)⁻¹ := by
  let b := (a : ZMod d).val
  have hb : b.Coprime d := by
    rw [← ZMod.isUnit_iff_coprime, show b = _ from rfl, ZMod.natCast_zmod_val,
      ZMod.isUnit_intCast_iff_isCoprime,Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact ha
  have he (n : ℕ) : d ∣ ((n:ℤ)-a).natAbs ↔ n ≡ b [MOD d] := by
    unfold b
    rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      sub_eq_zero, ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  have ht : Tendsto (fun X : ℕ => 2*X) atTop atTop := by
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    intro X; simp; omega
  have h := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop hb).comp
    (tendsto_natCast_atTop_atTop.comp ht)
  apply h.congr
  intro X
  simp only [Function.comp_apply,Nat.floor_natCast,primes,hit,he,← sum_filter,filter_filter,
    sum_const,nsmul_eq_mul,mul_one]

private theorem mean_one : Mean (fun _ => 1) 1 := by
  have he : hit 0 1 = fun _ => 1 := by funext n; simp [hit]
  simpa [he] using (mean_hit (a:=0) (d:=1) (by simp))

private theorem mean_pair {a : ℤ} {d e : ℕ} [NeZero d] [NeZero e]
    (hd : d.Coprime a.natAbs) (he : e.Coprime a.natAbs) (hc : d.Coprime e) :
    Mean (fun n => hit a d n * hit a e n) ((d.totient : ℝ)⁻¹ * (e.totient : ℝ)⁻¹) := by
  have h := mean_hit (hd.mul_left he)
  have hid : (fun n => hit a d n * hit a e n) = hit a (d*e) := by
    funext n
    unfold hit
    have hi : d*e ∣ ((n:ℤ)-a).natAbs ↔ d ∣ ((n:ℤ)-a).natAbs ∧ e ∣ ((n:ℤ)-a).natAbs :=
      ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
        fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [hi]
    split_ifs <;> simp_all
  rw [hid]
  rwa [Nat.totient_mul hc,Nat.cast_mul,mul_inv] at h

private def trial (a : ℤ) (p n : ℕ) : ℝ := hit a p n - hit a (p^2) n

private theorem trial_eq (a : ℤ) (p n : ℕ) :
    trial a p n = if p ∣ ((n:ℤ)-a).natAbs ∧ ¬p^2 ∣ ((n:ℤ)-a).natAbs then 1 else 0 := by
  have h : p^2 ∣ ((n:ℤ)-a).natAbs → p ∣ ((n:ℤ)-a).natAbs :=
    dvd_trans (dvd_pow_self _ (by decide))
  unfold trial hit
  split_ifs <;> simp_all

private theorem totient_sub {p : ℕ} (hp : p.Prime) :
    (p.totient : ℝ)⁻¹ - ((p^2).totient : ℝ)⁻¹ = (p:ℝ)⁻¹ := by
  rw [Nat.totient_prime hp,Nat.totient_prime_pow hp (by decide), Nat.cast_mul,
    Nat.cast_sub hp.one_le,Nat.cast_one, show 2-1=1 by decide,pow_one]
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h1 : (p:ℝ)-1 ≠ 0 := by linarith
  have h0 : (p:ℝ) ≠ 0 := by linarith
  field_simp

private theorem mean_trial {a : ℤ} {p : ℕ} (hp : p.Prime) (ha : p.Coprime a.natAbs) :
    Mean (trial a p) (p:ℝ)⁻¹ := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [← totient_sub hp]
  exact (mean_hit ha).sub (mean_hit (ha.pow_left 2))

private theorem mean_trial_pair {a : ℤ} {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hap : p.Coprime a.natAbs) (har : r.Coprime a.natAbs) (hpr : p ≠ r) :
    Mean (fun n => trial a p n * trial a r n) ((p:ℝ)⁻¹ * (r:ℝ)⁻¹) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : NeZero r := ⟨hr.ne_zero⟩
  have hc := (Nat.coprime_primes hp hr).mpr hpr
  rw [← totient_sub hp, ← totient_sub hr]
  have h := ((mean_pair hap har hc).sub (mean_pair hap (har.pow_left 2) (hc.pow_right 2))).sub
    ((mean_pair (hap.pow_left 2) har (hc.pow_left 2)).sub
      (mean_pair (hap.pow_left 2) (har.pow_left 2) ((hc.pow_left 2).pow_right 2)))

  convert! h using 1
  · funext n; unfold trial; ring
  · ring

private def centered (a : ℤ) (p n : ℕ) := trial a p n - (p:ℝ)⁻¹

private theorem covariance {a : ℤ} {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hap : p.Coprime a.natAbs) (har : r.Coprime a.natAbs) :
    Mean (fun n => centered a p n * centered a r n)
      (if r = p then (p:ℝ)⁻¹ - ((p:ℝ)⁻¹)^2 else 0) := by
  have ht : Mean (fun n => trial a p n * trial a r n)
      (if r = p then (p:ℝ)⁻¹ else (p:ℝ)⁻¹ * (r:ℝ)⁻¹) := by
    split
    · subst r
      have he : (fun n => trial a p n * trial a p n) = trial a p := by
        funext n
        rw [trial_eq]
        split <;> norm_num
      rw [he]
      exact mean_trial hp hap
    · exact mean_trial_pair hp hr hap har (Ne.symm ‹r ≠ p›)
  have h := ((ht.sub ((mean_trial hp hap).mul (r:ℝ)⁻¹)).sub
    ((mean_trial hr har).mul (p:ℝ)⁻¹)).add (mean_one.mul ((p:ℝ)⁻¹ * (r:ℝ)⁻¹))
  convert! h using 1
  · funext n; unfold centered; ring
  · split
    · subst r; ring
    · ring

private theorem variance {a : ℤ} (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ p.Coprime a.natAbs) :
    Mean (fun n => (∑ p ∈ S, centered a p n)^2)
      (∑ p ∈ S, ((p:ℝ)⁻¹ - ((p:ℝ)⁻¹)^2)) := by
  have he (p : ℕ) (hp : p ∈ S) :
      Mean (fun n => ∑ r ∈ S, centered a p n * centered a r n)
        ((p:ℝ)⁻¹ - ((p:ℝ)⁻¹)^2) := by
    have hh := Mean.sum (f:=fun r n => centered a p n * centered a r n)
      (c:=fun r => if r=p then (p:ℝ)⁻¹ - ((p:ℝ)⁻¹)^2 else 0) S
      (fun r hr => covariance (hs p hp).1 (hs r hr).1 (hs p hp).2 (hs r hr).2)
    simpa [hp] using hh
  have h := Mean.sum (f:=fun p n => ∑ r ∈ S, centered a p n * centered a r n)
    (c:=fun p => (p:ℝ)⁻¹ - ((p:ℝ)⁻¹)^2) S he
  simpa only [← mul_sum,← sum_mul,sq] using h

open Asymptotics
open scoped Classical

/-- Count m up to X satisfying P with 2m−1 prime. -/
def selected (P : ℕ → Prop) (X : ℕ) :=
  (Icc 1 X).filter fun m => (2*m-1).Prime ∧ P m

/-- A negligible count on the prime scale. -/
def Sparse (P : ℕ → Prop) : Prop :=
  (fun X : ℕ => ((selected P X).card : ℝ)) =o[atTop] (fun X : ℕ => (X:ℝ) / log X)

private theorem lower_weight {a : ℤ} {S : Finset ℕ} {P : ℕ → Prop}
    (hp : ∀ m, 1 ≤ m → P m → ∀ p ∈ S,
      ¬ (p ∣ (↑(2*m-1:ℕ)-a).natAbs ∧ ¬p^2 ∣ (↑(2*m-1:ℕ)-a).natAbs)) (X : ℕ) :
    ((selected P X).card : ℝ) * (∑ p ∈ S, (p:ℝ)⁻¹)^2 ≤
      ∑ n ∈ primes X, (∑ p ∈ S, centered a p n)^2 := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum_of_injOn (fun m => 2*m-1)
  · intro m hm k hk h
    change 2*m-1 = 2*k-1 at h
    simp only [SetLike.mem_coe, selected,mem_filter,mem_Icc] at hm hk
    omega
  · intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨hm,hq,-⟩ := mem_filter.mp hm
    have := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),hq⟩
  · intro m hm
    obtain ⟨hm,-,hP⟩ := mem_filter.mp hm
    have he : ∑ p ∈ S, centered a p (2*m-1) = ∑ p ∈ S, -(p:ℝ)⁻¹ := by
      apply sum_congr rfl
      intro p hp'
      rw [centered, trial_eq, ite_eq_right (hp m (mem_Icc.mp hm).1 hP p hp'), zero_sub]
    rw [he,sum_neg_distrib,neg_sq]
  · exact fun _ _ _ => sq_nonneg _

/-- If P excludes all exact first powers along a fixed reduced
progression, it holds on a density-zero set of prime predecessors.
The shift a and threshold M are fixed before X tends to infinity. -/
theorem sparse_of_ap {P : ℕ → Prop} {a : ℤ} {q b : ℕ} [NeZero q]
    (ha : a ≠ 0) (hb : b.Coprime q) (M : ℕ)
    (hp : ∀ m, 1 ≤ m → P m → ∀ p : ℕ, p.Prime → p ≡ b [MOD q] → M < p →
      ¬ (p ∣ (↑(2*m-1:ℕ)-a).natAbs ∧ ¬p^2 ∣ (↑(2*m-1:ℕ)-a).natAbs)) :
    Sparse P := by
  refine isLittleO_iff.mpr (fun ε hε => ?_)
  obtain ⟨S,hs,hl⟩ := ap_mass hb (max M a.natAbs) (4/ε)
  let L := ∑ p ∈ S, (p:ℝ)⁻¹
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hL' : 4 ≤ ε * L := by rw [mul_comm]; exact (div_le_iff₀ hε).mp hl
  have hpr (p : ℕ) (h : p ∈ S) : p.Prime ∧ p.Coprime a.natAbs := by
    obtain ⟨hh,-,ht⟩ := hs p h
    refine ⟨hh,hh.coprime_iff_not_dvd.mpr (fun hd => ?_)⟩
    exact (lt_of_le_of_lt (le_max_right _ _) ht).not_ge
      (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hd)
  have hlow := lower_weight (S:=S) (a:=a) (P:=P) (fun m h1 hm p h =>
    hp m h1 hm p (hs p h).1 (hs p h).2.1 ((le_max_left _ _).trans_lt (hs p h).2.2))
  have hm := variance S hpr
  unfold Mean at hm
  have hc : (∑ p ∈ S, ((p:ℝ)⁻¹ - ((p:ℝ)⁻¹)^2)) < 2*L :=
    lt_of_le_of_lt (show _ ≤ L from sum_le_sum fun _ _ => sub_le_self _ (sq_nonneg _)) (by linarith)
  filter_upwards [hm.eventually_lt_const hc,eventually_gt_atTop 1] with X hX hx
  have hx' : 1 < (X:ℝ) := by exact_mod_cast hx
  have hlog := log_pos hx'
  rw [norm_of_nonneg (by positivity),norm_of_nonneg (by positivity),← mul_div_assoc]
  apply (le_div_iff₀ hlog).mpr
  apply le_of_mul_le_mul_right _ (show 0 < L^2 by positivity)
  have hX' := (div_lt_iff₀ (show (0:ℝ) < ↑(2*X:ℕ) by positivity)).mp hX
  have hlog' := log_le_log (show (0:ℝ) < X by positivity)
    (show (X:ℝ) ≤ ↑(2*X:ℕ) by norm_cast; omega)
  calc
    _ = ((selected P X).card : ℝ) * L^2 * log X := by ring
    _ ≤ (∑ n ∈ primes X, (∑ p ∈ S, centered a p n)^2) * log (↑(2*X:ℕ)) :=
      mul_le_mul (hlow X) hlog' hlog.le (by positivity)
    _ ≤ 2*L * ↑(2*X:ℕ) := hX'.le
    _ = 4 * (L * X) := by push_cast; ring
    _ ≤ ε * L * (L * X) := mul_le_mul_of_nonneg_right hL' (by positivity)
    _ = _ := by ring

theorem Sparse.mono {P Q : ℕ → Prop} (hq : Sparse Q) (h : ∀ m, P m → Q m) : Sparse P := by
  refine isLittleO_iff.mpr (fun ε hε => ?_)
  filter_upwards [hq.bound hε] with X hx
  rw [norm_of_nonneg (by positivity)] at hx ⊢
  apply le_trans _ hx
  apply Nat.cast_le.mpr
  apply card_le_card
  intro m hm
  obtain ⟨hm,hp,ht⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hm,hp,h m ht⟩

theorem mem_selected {P : ℕ → Prop} {m X : ℕ} :
    m ∈ selected P X ↔ m ∈ Icc 1 X ∧ (2*m-1).Prime ∧ P m := mem_filter

theorem Sparse.or {P Q : ℕ → Prop} (hp : Sparse P) (hq : Sparse Q) :
    Sparse (fun m => P m ∨ Q m) := by
  unfold Sparse at hp hq
  refine isLittleO_iff.mpr (fun ε hε => ?_)
  filter_upwards [(hp.add hq).bound hε] with X hx
  rw [norm_of_nonneg (by positivity)] at hx ⊢
  apply le_trans _ hx
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro m hm
  obtain ⟨hm,ht,hh⟩ := mem_selected.mp hm
  exact mem_union.mpr (hh.imp (fun h => mem_filter.mpr ⟨hm,ht,h⟩)
    (fun h => mem_filter.mpr ⟨hm,ht,h⟩))

theorem sparse_exists_lt {P : ℕ → ℕ → Prop} (h : ∀ i, Sparse (P i)) (T : ℕ) :
    Sparse (fun m => ∃ i < T, P i m) := by
  induction T with
  | zero =>
    unfold Sparse
    have he (X : ℕ) : selected (fun m => ∃ i < 0, P i m) X = ∅ := by
      ext n
      simp [selected]
    simp only [he,card_empty,Nat.cast_zero]
    exact isLittleO_zero _ _
  | succ T ih =>
    apply (ih.or (h T)).mono
    rintro m ⟨i,hi,hm⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e|e
    · exact Or.inl ⟨i,e,hm⟩
    · exact Or.inr (e ▸ hm)
end MooreDensity.Boundary
end
