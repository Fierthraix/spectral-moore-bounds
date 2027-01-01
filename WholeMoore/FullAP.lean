module

public import FixedEuclid
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Densities of the congruences for primitive triples

A pair of moduli (m,r) specifies degrees congruent to 0 modulo m,
1 modulo r, and 3 modulo 4. Intersections take least common multiples
in each coordinate. The mass is zero for incompatible odd moduli.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox.Full

open Finset Filter
open scoped Classical Topology

abbrev Pair := ℕ × ℕ

def hit (w : Pair) (k : ℕ) := k ≡ 3 [MOD 4] ∧ k ≡ 0 [MOD w.1] ∧ k ≡ 1 [MOD w.2]

def merge (w v : Pair) : Pair := (w.1.lcm v.1, w.2.lcm v.2)

def mass (w : Pair) : ℚ :=
  if w.1.Coprime w.2 then 1 / (4 * (w.1:ℚ) * w.2) else 0

def valid (w : Pair) := Odd w.1 ∧ Odd w.2

theorem hit_merge (w v : Pair) (k : ℕ) : hit (merge w v) k ↔ hit w k ∧ hit v k := by
  simp only [hit,merge,← Nat.modEq_and_modEq_iff_modEq_lcm]
  tauto

theorem valid.merge {w v : Pair} (hw : valid w) (hv : valid v) : valid (Full.merge w v) :=
  ⟨(hw.1.mul hv.1).of_dvd_nat (Nat.lcm_dvd_mul _ _),
    (hw.2.mul hv.2).of_dvd_nat (Nat.lcm_dvd_mul _ _)⟩

def picked (P : ℕ → Prop) (X : ℕ) := (Icc 1 X).filter P

theorem mem_picked {P : ℕ → Prop} {X k : ℕ} :
    k ∈ picked P X ↔ k ∈ Icc 1 X ∧ P k := mem_filter

def freq (P : ℕ → Prop) (X : ℕ) := ((picked P X).card:ℝ)/X

def Density (P : ℕ → Prop) (c : ℝ) := Tendsto (freq P) atTop (𝓝 c)

theorem Density.false_ {P : ℕ → Prop} (h : ∀ n, ¬P n) : Density P 0 := by
  have he (X : ℕ) : picked P X = ∅ := by ext n; simp [mem_picked,h]
  unfold Density freq
  simp [he]

private theorem floor_limit (d : ℕ) (hd : 0 < d) :
    Tendsto (fun X : ℕ => ((X/d:ℕ):ℝ)/X) atTop (𝓝 (d:ℝ)⁻¹) := by
  have h := (tendsto_nat_floor_mul_div_atTop
    (by positivity : (0:ℝ) ≤ (d:ℝ)⁻¹)).comp tendsto_natCast_atTop_atTop
  apply h.congr
  intro X
  have hf : ⌊(d:ℝ)⁻¹ * X⌋₊ = X/d := by
    rw [mul_comm,← div_eq_mul_inv]
    apply (Nat.floor_eq_iff (by positivity)).mpr
    refine ⟨Nat.cast_div_le,?_⟩
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ X hd
  simp only [Function.comp_apply,hf]

theorem progression (d r : ℕ) (hd : 0 < d) :
    Density (fun k => k ≡ r [MOD d]) (d:ℝ)⁻¹ := by
  have hlim := floor_limit d hd
  have hup := hlim.add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    tendsto_natCast_atTop_atTop)
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim hup ?_ ?_
  · intro X
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    rw [← card_range (X/d)]
    let a := if r%d=0 then d else r%d
    have ha : 0 < a ∧ a ≤ d ∧ a%d = r%d := by
      have := Nat.mod_lt r hd
      unfold a
      split <;> simp_all; omega
    apply card_le_card_of_injOn (fun i => i*d+a)
    · intro i hi
      have h := mem_range.mp hi
      have hu := (Nat.le_div_iff_mul_le hd).mp (show i+1 ≤ X/d by omega)
      rw [Nat.succ_mul] at hu
      refine mem_picked.mpr ⟨mem_Icc.mpr ⟨ha.1.trans_le (Nat.le_add_left _ _), (Nat.add_le_add_left ha.2.1 _).trans hu⟩,?_⟩
      change (i*d+a)%d = r%d
      rw [Nat.add_mod,Nat.mul_mod_left,zero_add,Nat.mod_mod,ha.2.2]
    · intro i _ j _ he
      exact Nat.mul_right_cancel hd (Nat.add_right_cancel he)
  · intro X
    change _ ≤ ((X/d:ℕ):ℝ)/X + 1 / (X:ℝ)
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Nat.cast_one, ← Nat.cast_add,Nat.cast_le,← card_range (X/d+1)]
    apply card_le_card_of_injOn (fun k => k/d)
    · intro k hk
      have h := (mem_Icc.mp (mem_picked.mp hk).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h))
    · intro i hi j hj he
      have h := (mem_picked.mp hi).2.trans (mem_picked.mp hj).2.symm
      change i%d=j%d at h
      change i/d=j/d at he
      have hh := Nat.mod_add_div i d
      rw [h,he,Nat.mod_add_div] at hh
      exact hh.symm


theorem density_hit {w : Pair} (hw : valid w) : Density (hit w) (mass w : ℝ) := by
  by_cases h : w.1.Coprime w.2
  · have hc : Nat.Coprime 4 (w.1*w.2) :=
      (Nat.coprime_two_left.mpr (hw.1.mul hw.2)).pow_left 2
    obtain ⟨r,hr,hr'⟩ := Nat.chineseRemainder h 0 1
    obtain ⟨v,hv,hv'⟩ := Nat.chineseRemainder hc 3 r
    have he : hit w = fun k => k ≡ v [MOD 4*(w.1*w.2)] := by
      funext k
      apply propext
      rw [hit, ← Nat.modEq_and_modEq_iff_modEq_mul hc]
      have hh := (Nat.modEq_and_modEq_iff_modEq_mul h).mpr hv'
      rw [← Nat.modEq_and_modEq_iff_modEq_mul h]
      exact ⟨fun z => ⟨z.1.trans hv.symm, z.2.1.trans (hh.1.trans hr).symm,
        z.2.2.trans (hh.2.trans hr').symm⟩,
        fun z => ⟨z.1.trans hv,z.2.1.trans (hh.1.trans hr),z.2.2.trans (hh.2.trans hr')⟩⟩
    rw [he,mass, ite_eq_left h]
    push_cast
    rw [one_div,mul_assoc]
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using progression _ v (Nat.mul_pos (by decide : 0<4) (Nat.mul_pos hw.1.pos hw.2.pos))
  · rw [mass, ite_eq_right h, Rat.cast_zero]
    apply Density.false_
    rintro k ⟨_,h₁,h₂⟩
    have ht : 0 ≡ 1 [MOD w.1.gcd w.2] :=
      (h₁.symm.of_dvd (Nat.gcd_dvd_left _ _)).trans (h₂.of_dvd (Nat.gcd_dvd_right _ _))
    have hdiv := (Nat.modEq_iff_dvd' (by decide : 0 ≤ 1)).mp ht
    exact h (Nat.eq_one_of_dvd_one hdiv)

theorem freq_union (P Q : ℕ → Prop) (X : ℕ) :
    freq (fun k => P k ∨ Q k) X = freq P X + freq Q X - freq (fun k => P k ∧ Q k) X := by
  have hu : picked (fun k => P k ∨ Q k) X = picked P X ∪ picked Q X := by
    ext n; simp only [mem_picked,mem_union]; tauto
  have hi : picked (fun k => P k ∧ Q k) X = picked P X ∩ picked Q X := by
    ext n; simp only [mem_picked,mem_inter]; tauto
  unfold freq
  rw [hu,hi,← add_div,← sub_div, ← Nat.cast_add]
  congr 1
  exact eq_sub_of_add_eq (by rw [← Nat.cast_add,card_union_add_card_inter])

theorem Density.union {P Q : ℕ → Prop} {u v w : ℝ}
    (hu : Density P u) (hv : Density Q v) (hw : Density (fun k => P k ∧ Q k) w) :
    Density (fun k => P k ∨ Q k) (u+v-w) := by
  unfold Density at *
  exact ((hu.add hv).sub hw).congr fun X => (freq_union P Q X).symm

def covers {ι : Type} (S : Finset ι) (f : ι → Pair) (k : ℕ) := ∃ i ∈ S, hit (f i) k

theorem covers_density {ι : Type} (S : Finset ι) (f : ι → Pair)
    (hf : ∀ i ∈ S, valid (f i)) : ∃ c, Density (covers S f) c := by
  induction S using Finset.induction_on generalizing f with
  | empty => exact ⟨0, Density.false_ (by simp [covers])⟩
  | @insert i S hi ih =>
    have hfi := hf i (mem_insert_self _ _)
    have hfs : ∀ j ∈ S, valid (f j) := fun j hj => hf j (mem_insert_of_mem hj)
    obtain ⟨c,hc⟩ := ih f hfs
    obtain ⟨d,hd⟩ := ih (fun j => merge (f i) (f j)) (fun j hj => hfi.merge (hfs j hj))
    have he : covers (insert i S) f = fun k => hit (f i) k ∨ covers S f k := by
      funext k; simp [covers]
    have hj : covers S (fun j => merge (f i) (f j)) = fun k => hit (f i) k ∧ covers S f k := by
      funext k; simp [covers,hit_merge]; grind
    rw [he]
    rw [hj] at hd
    exact ⟨_,(density_hit hfi).union hc hd⟩

end MooreDensity.DetBox.Full
end
