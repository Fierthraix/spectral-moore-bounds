module

public import ThinSequence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
/-!
# Uniform asymptotic control of the excess over the projective plane order
-/

@[expose] public section
namespace MooreArithmetic
noncomputable section
open Matrix SharpMoore SharpMoore.General


open Filter Topology

/-- A purely numerical comparison. The logarithm is natural. -/
theorem log_excess {r k v B : ℕ} (hr : 1 ≤ r) (hk : k=2^r+1) (hB : 1 ≤ B)
    (hl : 2*(k*(k-1)+1) ≤ v) (hu : v ≤ 2*(k*(k-1)+k/(B*r+1))) :
    let x := ((v:ℝ) - ↑(2*(k*(k-1)+1) : ℕ)) * Real.log k / k
    0 ≤ x ∧ x ≤ 4/(B:ℝ) := by
  have hpos : 0 < k := by rw [hk]; exact Nat.succ_pos _
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hpos
  have hB₀ : (0:ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hlog : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hpos)
  have hu' : k ≤ 2^(r+1) := by
    have : 0 < (2:ℕ)^r := by positivity
    rw [pow_succ]
    omega
  have hlg : Real.log k ≤ 2*(r:ℝ) := by
    have he : (k:ℝ) ≤ (2:ℝ)^(r+1) := by exact_mod_cast hu'
    have hh := Real.log_le_log hk₀ he
    rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hh
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  let q := k/(B*r+1)
  let w := 2*(k*(k-1)+1)
  have hp : (0:ℝ) ≤ (v:ℝ)-w := sub_nonneg.mpr (by exact_mod_cast hl)
  have hd : (v:ℝ)-w ≤ 2*(q:ℝ) := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show v ≤ 2*q+w by unfold q w;omega)
  have hq : (q:ℝ)*(B*r:ℝ) ≤ k := by
    exact_mod_cast ((Nat.mul_le_mul_left q (Nat.le_succ (B*r))).trans
      (Nat.div_mul_le_self k (B*r+1)))
  refine ⟨div_nonneg (mul_nonneg hp hlog) hk₀.le,(div_le_div_iff₀ hk₀ hB₀).mpr ?_⟩
  calc
    _ ≤ (2*(q:ℝ)*(2*r))*B :=
      mul_le_mul_of_nonneg_right (mul_le_mul hd hlg hlog (by positivity)) hB₀.le
    _ = 4*((q:ℝ)*(B*r:ℝ)) := by ring
    _ ≤ 4*(k:ℝ) := mul_le_mul_of_nonneg_left hq (by norm_num)

theorem finite_maximum {S : Set ℕ} {m M : ℕ} (hm : m ∈ S) (hM : ∀ n ∈ S, n ≤ M) :
    ∃ v, IsGreatest S v ∧ m ≤ v ∧ v ≤ M := by
  classical
  let P := fun n => n ∈ S
  have h : P (Nat.findGreatest P M) := Nat.findGreatest_spec (hM m hm) hm
  refine ⟨Nat.findGreatest P M,⟨h,?_⟩,Nat.le_findGreatest (hM m hm) hm,hM _ h⟩
  exact fun n hn => Nat.le_findGreatest (hM n hn) hn

/-- Along one strictly increasing sequence of degrees, for *any* varying
choice of threshold in the closed interval, the true maximum exceeds the
attainable projective order by o(k / log k). -/
theorem uniform_excess :
    ∃ k : ℕ → ℕ, StrictMono k ∧ (∀ i, ∃ r : ℕ, r.Prime ∧ r%6=1 ∧ k i=2^r+1) ∧
      ∀ b : ℕ → ℝ, (∀ i, Real.sqrt ((k i:ℝ)-1) ≤ b i ∧ b i ≤ Real.sqrt (k i)) →
        ∃ v : ℕ → ℕ, (∀ i, IsGreatest (sortedOrders (k i) (b i)) (v i)) ∧
          Tendsto (fun i => ((v i:ℝ) - ↑(2*(k i*(k i-1)+1) : ℕ)) *
            Real.log (k i) / (k i:ℝ)) atTop (𝓝 0) := by
  classical
  choose f hf using thin_sequence
  let acc : ℕ → ℕ := Nat.rec 0 (fun i x => f (i+1) x)
  let r := fun i => acc (i+1)
  let k : ℕ → ℕ := fun i => 2^(r i)+1
  have he (i : ℕ) : r i = f (i+1) (acc i) := rfl
  have hr (i : ℕ) : 1 ≤ r i := (hf (i+1) (acc i)).2.1.one_lt.le
  refine ⟨k,strictMono_nat_of_lt_succ ?_,?_,?_⟩
  · intro i
    have ht : r i < r (i+1) := (hf (i+1+1) (acc (i+1))).1
    exact Nat.add_lt_add_right (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) ht) 1
  · intro i
    exact ⟨r i,(hf (i+1) (acc i)).2.1,(hf (i+1) (acc i)).2.2.1,rfl⟩
  intro b hb
  have hx (i : ℕ) : ∃ v, IsGreatest (sortedOrders (k i) (b i)) v ∧
      2*(k i*(k i-1)+1) ≤ v ∧ v ≤ 2*(k i*(k i-1)+k i/((i+1)*r i+1)) := by
    have h := (hf (i+1) (acc i)).2.2.2 (b i) (hb i).1 (hb i).2
    exact finite_maximum h.1 h.2
  choose v hv using hx
  refine ⟨v,fun i => (hv i).1,?_⟩
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (4:ℝ)).comp (tendsto_add_atTop_nat 1)
  have hbound (i : ℕ) := log_excess (k:=k i) (B:=i+1) (hr i) rfl (by omega)
    (hv i).2.1 (hv i).2.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun i => (hbound i).1) (fun i => (hbound i).2)

end
end MooreArithmetic

