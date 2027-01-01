module

public import BoundaryAP
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Avoidance of exact prime divisors in a fixed progression

For positive integers the local probability at p is 1/p − 1/p².
Coprime divisor counts yield pairwise independence in the limit.
This proof only averages over the integers, with the prime progression
entering through its divergent reciprocal mass.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox

open Finset Filter
open scoped Topology Classical

def natSelected (P : ℕ → Prop) (X : ℕ) := (Icc 1 X).filter P

theorem mem_natSelected {P : ℕ → Prop} {n X : ℕ} :
    n ∈ natSelected P X ↔ n ∈ Icc 1 X ∧ P n := mem_filter

def DensityZero (P : ℕ → Prop) : Prop :=
  Tendsto (fun X : ℕ => ((natSelected P X).card : ℝ) / X) atTop (𝓝 0)

private def Mean (f : ℕ → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun X : ℕ => (∑ n ∈ Icc 1 X, f n) / X) atTop (𝓝 c)

private theorem Mean.sub {f g : ℕ → ℝ} {c d : ℝ} (hf : Mean f c) (hg : Mean g d) :
    Mean (fun n => f n - g n) (c-d) := by
  unfold Mean at *
  simpa only [sum_sub_distrib,sub_div] using hf.sub hg

private theorem Mean.add {f g : ℕ → ℝ} {c d : ℝ} (hf : Mean f c) (hg : Mean g d) :
    Mean (fun n => f n + g n) (c+d) := by
  unfold Mean at *
  simpa only [sum_add_distrib,add_div] using hf.add hg

private theorem Mean.mul {f : ℕ → ℝ} {c : ℝ} (hf : Mean f c) (d : ℝ) :
    Mean (fun n => d * f n) (d*c) := by
  unfold Mean at *
  simpa only [← mul_sum, mul_div_assoc] using hf.const_mul d

private theorem Mean.sum {f : ℕ → ℕ → ℝ} {c : ℕ → ℝ} (S : Finset ℕ)
    (hf : ∀ i ∈ S, Mean (f i) (c i)) :
    Mean (fun n => ∑ i ∈ S, f i n) (∑ i ∈ S, c i) := by
  unfold Mean at *
  apply (tendsto_finsetSum S hf).congr
  intro X
  simp only [← sum_div]
  rw [sum_comm]

private def hit (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

private theorem mean_hit {d : ℕ} (hd : 0 < d) : Mean (hit d) (d:ℝ)⁻¹ := by
  have h := (tendsto_nat_floor_mul_div_atTop
    (by positivity : (0:ℝ) ≤ (d:ℝ)⁻¹)).comp tendsto_natCast_atTop_atTop
  apply h.congr
  intro X
  have he : ((Icc 1 X).filter (fun n => d ∣ n)) =
      (range X.succ).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
    ext n
    simp only [mem_filter,mem_Icc,mem_range]
    omega
  have hf : ⌊(d:ℝ)⁻¹ * X⌋₊ = X/d := by
    rw [mul_comm,← div_eq_mul_inv]
    apply (Nat.floor_eq_iff (by positivity)).mpr
    refine ⟨Nat.cast_div_le,?_⟩
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ X hd
  simp only [Function.comp_apply,hf,hit,← sum_filter,he,Nat.card_multiples',
    sum_const,nsmul_eq_mul,mul_one]

private theorem mean_one : Mean (fun _ => 1) 1 := by
  have he : hit 1 = fun _ => 1 := by funext n; simp [hit]
  simpa [he] using mean_hit (show (0:ℕ) < 1 by decide)

private theorem mean_pair {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hc : d.Coprime e) :
    Mean (fun n => hit d n * hit e n) ((d:ℝ)⁻¹ * (e:ℝ)⁻¹) := by
  have h := mean_hit (Nat.mul_pos hd he)
  have hid : (fun n => hit d n * hit e n) = hit (d*e) := by
    funext n
    unfold hit
    have hi : d*e ∣ n ↔ d ∣ n ∧ e ∣ n :=
      ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
        fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [hi]
    split_ifs <;> simp_all
  rw [hid]
  rwa [Nat.cast_mul,mul_inv] at h

private def trial (p n : ℕ) : ℝ := hit p n - hit (p^2) n

private theorem trial_eq (p n : ℕ) :
    trial p n = if p ∣ n ∧ ¬p^2 ∣ n then 1 else 0 := by
  have h : p^2 ∣ n → p ∣ n := dvd_trans (dvd_pow_self _ (by decide))
  unfold trial hit
  split_ifs <;> simp_all

private def mass (p : ℕ) := (p:ℝ)⁻¹ - ((p^2:ℕ):ℝ)⁻¹

private theorem mean_trial {p : ℕ} (hp : p.Prime) : Mean (trial p) (mass p) :=
  (mean_hit hp.pos).sub (mean_hit (pow_pos hp.pos 2))

private theorem mean_trial_pair {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) :
    Mean (fun n => trial p n * trial r n) (mass p * mass r) := by
  have hc := (Nat.coprime_primes hp hr).mpr hpr
  have h := ((mean_pair hp.pos hr.pos hc).sub
    (mean_pair hp.pos (pow_pos hr.pos 2) (hc.pow_right 2))).sub
    ((mean_pair (pow_pos hp.pos 2) hr.pos (hc.pow_left 2)).sub
      (mean_pair (pow_pos hp.pos 2) (pow_pos hr.pos 2) (hc.pow 2 2)))
  convert! h using 1
  · funext n; unfold trial; ring
  · unfold mass; ring

private def centered (p n : ℕ) := trial p n - mass p

private theorem covariance {p r : ℕ} (hp : p.Prime) (hr : r.Prime) :
    Mean (fun n => centered p n * centered r n)
      (if r = p then mass p - (mass p)^2 else 0) := by
  have ht : Mean (fun n => trial p n * trial r n)
      (if r = p then mass p else mass p * mass r) := by
    split
    · subst r
      have he : (fun n => trial p n * trial p n) = trial p := by
        funext n
        rw [trial_eq]
        split <;> norm_num
      rw [he]
      exact mean_trial hp
    · exact mean_trial_pair hp hr (Ne.symm ‹r ≠ p›)
  have h := ((ht.sub ((mean_trial hp).mul (mass r))).sub
    ((mean_trial hr).mul (mass p))).add (mean_one.mul (mass p * mass r))
  convert! h using 1
  · funext n; unfold centered; ring
  · split
    · subst r; ring
    · ring

private theorem variance (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime) :
    Mean (fun n => (∑ p ∈ S, centered p n)^2)
      (∑ p ∈ S, (mass p - (mass p)^2)) := by
  have he (p : ℕ) (hp : p ∈ S) :
      Mean (fun n => ∑ r ∈ S, centered p n * centered r n)
        (mass p - (mass p)^2) := by
    have hh := Mean.sum (f:=fun r n => centered p n * centered r n)
      (c:=fun r => if r=p then mass p - (mass p)^2 else 0) S
      (fun r hr => covariance (hs p hp) (hs r hr))
    simpa [hp] using hh
  have h := Mean.sum (f:=fun p n => ∑ r ∈ S, centered p n * centered r n)
    (c:=fun p => mass p - (mass p)^2) S he
  simpa only [← mul_sum,← sum_mul,sq] using h

private theorem lower_weight {S : Finset ℕ} {P : ℕ → Prop}
    (hp : ∀ n, P n → ∀ p ∈ S, ¬ (p ∣ n ∧ ¬p^2 ∣ n)) (X : ℕ) :
    ((natSelected P X).card : ℝ) * (∑ p ∈ S, mass p)^2 ≤
      ∑ n ∈ Icc 1 X, (∑ p ∈ S, centered p n)^2 := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show natSelected P X ⊆ Icc 1 X from filter_subset _ _) (fun _ _ _ => sq_nonneg _))
  apply sum_le_sum
  intro n hn
  have he : ∑ p ∈ S, centered p n = ∑ p ∈ S, -mass p := by
    apply sum_congr rfl
    intro p hp'
    rw [centered, trial_eq, ite_eq_right (hp n (mem_filter.mp hn).2 p hp'), zero_sub]
  rw [he,sum_neg_distrib,neg_sq]

theorem zero_of_ap {P : ℕ → Prop} {q b : ℕ} [NeZero q] (hb : b.Coprime q) (M : ℕ)
    (hp : ∀ n, P n → ∀ p : ℕ, p.Prime → p ≡ b [MOD q] → M < p →
      ¬ (p ∣ n ∧ ¬p^2 ∣ n)) : DensityZero P := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨S,hs,hl⟩ := Boundary.ap_mass hb M (4/ε)
  let L := ∑ p ∈ S, mass p
  have hmass : 4/ε ≤ 2 * L := by
    unfold L
    rw [mul_sum]
    apply hl.trans
    refine sum_le_sum fun p h => ?_
    have hpos : (2:ℝ) ≤ p := by exact_mod_cast (hs p h).1.two_le
    have hpos' : (0:ℝ) < p := by linarith
    unfold mass
    rw [Nat.cast_pow]
    field_simp
    linarith
  have hL : 0 < L := by linarith [show (0:ℝ) < 4/ε by positivity]
  have hL' : 2 ≤ ε * L := by linarith [(div_le_iff₀ hε).mp hmass]
  have hlow := lower_weight (S:=S) (P:=P) (fun n hn p h =>
    hp n hn p (hs p h).1 (hs p h).2.1 (hs p h).2.2)
  have hm := variance S (fun p h => (hs p h).1)
  unfold Mean at hm
  have hc : (∑ p ∈ S, (mass p - (mass p)^2)) < 2*L :=
    lt_of_le_of_lt (show _ ≤ L from sum_le_sum fun _ _ => sub_le_self _ (sq_nonneg _)) (by linarith)
  filter_upwards [hm.eventually_lt_const hc] with X hX
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ L^2 from sq_nonneg L)
  calc
    _ = ((natSelected P X).card : ℝ) * L^2 / X := by ring
    _ ≤ (∑ n ∈ Icc 1 X, (∑ p ∈ S, centered p n)^2) / (X:ℝ) :=
      div_le_div_of_nonneg_right (hlow X) (by positivity)
    _ < 2*L := hX
    _ ≤ ε * L^2 := by rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hL' hL.le

theorem DensityZero.mono {P Q : ℕ → Prop} (hq : DensityZero Q)
    (h : ∀ m, P m → Q m) : DensityZero P := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq
    (fun _ => by positivity) ?_
  intro X
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro m hm
  obtain ⟨hi,hp⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hi,h m hp⟩

theorem DensityZero.or {P Q : ℕ → Prop} (hp : DensityZero P) (hq : DensityZero Q) :
    DensityZero (fun m => P m ∨ Q m) := by
  have ht := Tendsto.add hp hq
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => by positivity) ?_
  intro X
  simp only [← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro m hm
  obtain ⟨hi,hh⟩ := mem_natSelected.mp hm
  exact mem_union.mpr (hh.imp (fun h => mem_filter.mpr ⟨hi,h⟩)
    (fun h => mem_filter.mpr ⟨hi,h⟩))

theorem zero_impossible {P : ℕ → Prop} (h : ∀ n, ¬P n) : DensityZero P := by
  unfold DensityZero
  have he (X : ℕ) : natSelected P X = ∅ := by
    ext n
    simp [natSelected,h]
  simp only [he,card_empty,Nat.cast_zero,zero_div]
  exact tendsto_const_nhds

theorem zero_exists_le {P : ℕ → ℕ → Prop} (h : ∀ i, DensityZero (P i)) (T : ℕ) :
    DensityZero (fun m => ∃ i ≤ T, P i m) := by
  induction T with
  | zero => simpa using h 0
  | succ T ih =>
    apply (ih.or (h (T+1))).mono
    rintro m ⟨i,hi,hm⟩
    rcases Nat.lt_or_eq_of_le hi with e|e
    · exact Or.inl ⟨i,by omega,hm⟩
    · exact Or.inr (e ▸ hm)

theorem DensityZero.affine {P : ℕ → Prop} (hp : DensityZero P)
    (v x : ℕ) (hv : 0 < v) : DensityZero (fun k => P (v*k+x)) := by
  let d := v+x
  have hd : 0 < d := by unfold d; omega
  have ht : Tendsto (fun X : ℕ => d*X) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun X => Nat.le_mul_of_pos_left X hd) tendsto_id
  unfold DensityZero at hp
  have hb := (hp.comp ht).const_mul (d:ℝ)
  rw [mul_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => by positivity) ?_
  intro X
  have hc : (natSelected (fun k => P (v*k+x)) X).card ≤ (natSelected P (d*X)).card := by
    apply card_le_card_of_injOn (fun k => v*k+x)
    · intro k hk
      obtain ⟨hi,hk⟩ := mem_filter.mp hk
      obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hi
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨?_,?_⟩,hk⟩
      · exact (Nat.mul_pos hv hk₁).trans_le (Nat.le_add_right _ _)
      · unfold d
        rw [Nat.add_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hk₂)
          (Nat.le_mul_of_pos_right _ (by omega))
    · intro a _ b _ e
      exact Nat.mul_left_cancel hv (Nat.add_right_cancel e)
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))
  simp only [Function.comp_apply,Nat.cast_mul]
  exact le_of_eq (by field_simp)

end MooreDensity.DetBox
end
