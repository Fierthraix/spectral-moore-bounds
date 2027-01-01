module

public import FullAP
public import TailDivisors

/-!
# Bounding the sum for all primitive triples

The progressions from 3,4,5 and 5,12,13 are disjoint. We subtract their
intersections with every later progression before summing. For the tail, the factor
d⁴−e⁴ is at least d³(d−e), and summing over the latter gap saves a power.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox.Full

open Finset

def primary : Pair := (25,9)

theorem primary_valid : valid primary := by unfold valid; decide
theorem primary_mass : mass primary = 1/900 := by decide +kernel

def secondary : Pair := (169,25)

theorem secondary_valid : valid secondary := by unfold valid; decide

def anchors (k : ℕ) := hit primary k ∨ hit secondary k

theorem anchor_disjoint {k : ℕ} (h₁ : hit primary k) (h₂ : hit secondary k) : False := by
  have h : 0 ≡ 1 [MOD 25] := h₁.2.1.symm.trans h₂.2.2
  exact (by decide : ¬ 0 ≡ 1 [MOD 25]) h

def anchorMass := mass primary + mass secondary

def moduli (d e : ℕ) : Pair := ((d^2+e^2)^2, (d^2-e^2)^2)

def ok (d e : ℕ) : Prop := 0 < e ∧ e < d ∧ Nat.Coprime d e ∧ Odd (d+e)
instance (d e : ℕ) : Decidable (ok d e) := by unfold ok; infer_instance

def choices (d : ℕ) := (Icc 1 d).filter (ok d)

def net (w : Pair) := mass w - (mass (merge primary w) + mass (merge secondary w))

def sumCost (B : ℕ) : ℚ := anchorMass + ∑ d ∈ Icc 1 B, ∑ e ∈ choices d, net (moduli d e)

theorem sumCost_thirty : sumCost 30 ≤ 11849307/10000000000 := by decide +kernel

variable {d e : ℕ}

theorem ok.primitive (h : ok d e) :
    Nat.Coprime (2*d*e) (d^2-e^2) ∧ Odd (d^2-e^2) ∧ Odd (d^2+e^2) ∧
      (2*d*e)^2 + (d^2-e^2)^2 = (d^2+e^2)^2 := by
  obtain ⟨hp,hd,hc,ho⟩ := h
  have he := Nat.pow_le_pow_left hd.le 2
  have h' := Nat.odd_iff.mp ho
  have ht : Odd (d^2-e^2) := by
    have hdm := Nat.pow_mod d 2 2
    have hem := Nat.pow_mod e 2 2
    rcases (by omega : d%2=0 ∧ e%2=1 ∨ d%2=1 ∧ e%2=0) with hh|hh <;>
      rw [hh.1] at hdm <;> rw [hh.2] at hem <;> exact Nat.odd_iff.mpr (by norm_num at *; omega)
  have hn : Odd (d^2+e^2) := by
    have h₂ := Nat.odd_iff.mp ht
    exact Nat.odd_iff.mpr (by omega)
  have hh : PythagoreanTriple (↑(2*d*e:ℕ)) (↑(d^2-e^2:ℕ)) (↑(d^2+e^2:ℕ)) ∧
      Int.gcd (↑(2*d*e:ℕ)) (↑(d^2-e^2:ℕ)) = 1 := by
    apply PythagoreanTriple.coprime_classification.mpr
    refine ⟨(d:ℤ),(e:ℤ),Or.inr ⟨by push_cast; rfl,by rw [Nat.cast_sub he]; push_cast; rfl⟩,
      Or.inl (by push_cast; rfl),?_,by omega⟩
    rw [Int.gcd_natCast_natCast]
    exact hc
  rw [Int.gcd_natCast_natCast] at hh
  exact ⟨hh.2,ht,hn,by rw [sq (2*d*e),sq (d^2-e^2),sq (d^2+e^2)]; exact_mod_cast hh.1.eq⟩

theorem ok.valid (h : ok d e) : valid (moduli d e) :=
  ⟨h.primitive.2.2.1.pow,h.primitive.2.1.pow⟩

private theorem net_le (h : ok d e) :
    (net (moduli d e):ℝ) ≤ 1 / (4*(d:ℝ)^6) * (1/((d-e:ℕ):ℝ)^2) := by
  have hd : 0 < d := by have := h.2.1; omega
  have he : 0 < d-e := Nat.sub_pos_of_lt h.2.1
  have hv : e^2 < d^2 := Nat.pow_lt_pow_left h.2.1 (by decide)
  have hh : 0 < d^2-e^2 := by omega
  have hbound : (d-e)*d^3 ≤ (d^2+e^2)*(d^2-e^2) := by
    rw [show d^2-e^2 = (d+e)*(d-e) by rw [sq,sq,Nat.mul_self_sub_mul_self_eq]]
    rw [← mul_assoc, mul_comm _ (d-e)]
    exact Nat.mul_le_mul_left _ (show d^3 ≤ (d^2+e^2)*(d+e) by nlinarith)
  have hm (w : Pair) : 0 ≤ mass w := by unfold mass; split <;> positivity
  unfold net
  push_cast
  apply le_trans (sub_le_self _ (add_nonneg (Rat.cast_nonneg.mpr (hm _)) (Rat.cast_nonneg.mpr (hm _))))
  unfold mass
  split
  · simp only [moduli]
    push_cast
    have ht : ((d-e:ℕ):ℝ)* (d:ℝ)^3 ≤ (↑(d^2+e^2:ℕ):ℝ) * ↑(d^2-e^2:ℕ) := by
      exact_mod_cast hbound
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow] at ht
    have hh' := pow_le_pow_left₀ (by positivity) ht 2
    field_simp
    nlinarith
  · simp only [Rat.cast_zero]; positivity

private theorem row_net_le (d : ℕ) :
    (∑ e ∈ choices d, (net (moduli d e):ℝ)) ≤ 1 / (2*(d:ℝ)^6) := by
  have hsum : (∑ e ∈ choices d, 1/((d-e:ℕ):ℝ)^2) ≤ 2/((0:ℕ)+1:ℝ) := by
    apply le_trans _ (inverse_sq_tail 0 d)
    apply sum_le_sum_of_injOn (fun e => d-e)
    · intro i hi j hj he
      have hi' := (mem_filter.mp hi).2.2.1
      have hj' := (mem_filter.mp hj).2.2.1
      dsimp at he
      omega
    · intro n hn
      obtain ⟨e,he,rfl⟩ := mem_image.mp hn
      exact mem_Ioc.mpr ⟨Nat.sub_pos_of_lt (mem_filter.mp he).2.2.1,Nat.sub_le _ _⟩
    · exact fun _ _ => le_rfl
    · exact fun _ _ _ => by positivity
  apply le_trans (sum_le_sum fun e he => net_le (mem_filter.mp he).2)
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  push_cast
  exact le_of_eq (by ring)

private theorem step_cost {d : ℕ} (h : 2 ≤ d) :
    10 * (1 / (2*(d:ℝ)^6)) ≤ 1/((d-1:ℕ):ℝ)^5 - 1/(d:ℝ)^5 := by
  have hp : 0 < d-1 := by omega
  have hd : (d:ℝ) = ((d-1:ℕ):ℝ)+1 := by
    exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ d by omega)).symm
  rw [hd]
  set z := ((d-1:ℕ):ℝ)
  have hz : 0 < z := by unfold z; exact_mod_cast hp
  field_simp
  ring_nf
  exact le_add_of_nonneg_left (by positivity)

private theorem tail_cost (B : ℕ) (hB : 30 ≤ B) :
    (∑ d ∈ Ioc 30 B, ∑ e ∈ choices d, (net (moduli d e):ℝ)) ≤ 1/243000000 := by
  apply le_trans (sum_le_sum fun d _ => row_net_le d)
  rw [show Ioc 30 B = Ico 31 (B+1) by
    ext d; rw [mem_Ioc,mem_Ico]; omega]
  let f (d : ℕ) := -(1 : ℝ) / ((d-1:ℕ):ℝ)^5
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 10)
  rw [mul_sum]
  calc
    _ ≤ ∑ d ∈ Ico 31 (B+1), (f (d+1)-f d) := by
      apply sum_le_sum
      intro d hd
      have hd' := (mem_Ico.mp hd).1
      unfold f
      rw [Nat.add_sub_cancel,neg_div,neg_div,sub_neg_eq_add,add_comm,← sub_eq_add_neg]
      exact step_cost (by omega)
    _ = f (B+1)-f 31 := sum_Ico_sub f (by omega)
    _ ≤ _ := by
      unfold f
      rw [neg_div,neg_div,sub_neg_eq_add]
      exact (add_le_of_nonpos_left (by simp only [neg_nonpos]; positivity)).trans_eq (by norm_num)

theorem cost_bound (B : ℕ) (hB : 30 ≤ B) :
    (sumCost B:ℝ) ≤ 1184935/1000000000 := by
  have he : Icc 1 B = Icc 1 30 ∪ Ioc 30 B := by
    ext d; rw [mem_union,mem_Icc,mem_Icc,mem_Ioc]; omega
  have hd : Disjoint (Icc 1 30) (Ioc 30 B) :=
    disjoint_left.mpr fun _ h h' => (mem_Ioc.mp h').1.not_ge (mem_Icc.mp h).2
  have hs := (Rat.cast_le (K := ℝ)).mpr sumCost_thirty
  unfold sumCost at *
  rw [he,sum_union hd,← add_assoc]
  push_cast at hs ⊢
  linarith [tail_cost B hB]

end MooreDensity.DetBox.Full
end
