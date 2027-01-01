module

public import ShiftSieve

/-!
# Cost of the two orientations on a genuine grid

When the fixed coordinate is y, all its prime factors divide k−1.
These factors are disjoint from the retained slice primes and give
an additional half for each distinct prime. In the other orientation
the omitted primes are discarded.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox.Wide
open Finset

def tilt (f : Bool) (m : ℕ) : ℝ :=
  if f then (1/2:ℝ)^m.primeFactors.card else 1

theorem shift_cost {C : ℝ} {k a b u y v x : ℕ} (G : Grid k a b u y v x)
    (hC : 0<C) (ho : ordinary C k) (f : Bool) (N M m A B i j : ℕ)
    (hn : N≤M) (hm : m≤2^M)
    (hh : if f then m=y ∧ u=A+m^2*i ∧ x=B+m^2*j
          else m=x ∧ v=A+m^2*i ∧ y=B+m^2*j) :
    1 ≤ C*(1+(M:ℝ))^(37/50:ℝ)*tilt f m*
      Soft.survive (smallP N) (clippedShift f (signA k a b) (signB b) m A B i j) := by
  let P := (smallP N).filter (fun p => p.Prime ∧ 11 ≤ p ∧ ¬p ∣ m)
  let Q := if f then m.primeFactors else ∅
  have hP : P ⊆ (2^M:ℕ).primesLE := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(small_mem.mp h).1.trans
      (Nat.pow_le_pow_right (by decide) ((Nat.div_le_self _ _).trans hn)),h'.1⟩
  have hQ : Q ⊆ m.primeFactors := by unfold Q; split <;> simp
  have hQ' : Q ⊆ (2^M:ℕ).primesLE := by
    intro p hp
    obtain ⟨h,h',hm'⟩ := Nat.mem_primeFactors.mp (hQ hp)
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hm') h').trans hm,h⟩
  have hd : Disjoint Q P := disjoint_left.mpr fun _ hq hp =>
    (mem_filter.mp hp).2.2.2 (Nat.dvd_of_mem_primeFactors (hQ hq))
  have he (p : ℕ) : clippedShift f (signA k a b) (signB b) m A B i j p =
      if p.Prime ∧ 11 ≤ p ∧ ¬p ∣ m then hit k p else 0 := by
    cases f
    · simp only [Bool.false_eq_true,ite_false] at hh
      rw [hh.1]
      rw [hh.1] at hh
      exact clippedX_hit G A B i j p hh.2.1 hh.2.2
    · simp only [ite_true] at hh
      rw [hh.1]
      rw [hh.1] at hh
      exact clippedY_hit G A B i j p hh.2.1 hh.2.2
  have h₁ : Soft.survive P (hit k) =
      Soft.survive (smallP N) (clippedShift f (signA k a b) (signB b) m A B i j) := by
    unfold P Soft.survive
    rw [prod_filter]
    apply prod_congr rfl
    intro p _
    rw [he]
    split <;> simp
  have h₂ : Soft.survive Q (hit k) = tilt f m := by
    unfold Q Soft.survive tilt
    cases f
    · simp
    simp only [ite_true] at hh ⊢
    have hmk : m ∣ k-1 := by
      rw [hh.1,G.degree,mul_add,mul_comm x u,G.det,
        show v*y+1+x*y=y*(x+v)+1 by ring,Nat.add_sub_cancel]
      exact dvd_mul_right _ _
    rw [← prod_const]
    apply prod_congr rfl
    intro p hp
    have hpk := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hmk
    norm_num [hit,hpk]
  have H := normal_cost ho (Q ∪ P) (union_subset hQ' hP)
  rw [mul_assoc]
  refine H.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← h₂,← h₁]
  exact le_of_eq (prod_union hd)

end MooreDensity.DetBox.Wide
end
