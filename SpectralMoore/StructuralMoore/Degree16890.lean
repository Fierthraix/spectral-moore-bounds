module

public import UnitTests
import Mathlib.Tactic.NormNum.Prime

/-!
# Additional exact maxima certified by the unit tests

Write k as a small factor times a prime. When k−1 is prime as well,
every candidate class size is k−1, a divisor of the small factor, or
that divisor times the large prime.
-/

@[expose] public section
namespace MooreArithmetic
open SharpMoore.General

theorem split_classes {k t r a : ℕ} (hkr : k = t*r) (hr : Nat.Prime r)
    (hq : Nat.Prime (k-1)) (ha : 1 < a) (hu : a ≤ k) (hd : a ∣ k*(k-1)) :
    a = k-1 ∨ ∃ m, m ∣ t ∧ (a = m ∨ a = m*r) := by
  have := hq.two_le
  obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hd
  rcases (Nat.dvd_prime hq).mp hy with rfl | rfl
  · rw [hkr] at hx
    obtain ⟨m,z,hm,hz,rfl⟩ := Nat.dvd_mul.mp hx
    refine Or.inr ⟨m, hm, ?_⟩
    rcases (Nat.dvd_prime hr).mp hz with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  · exact Or.inl (Nat.eq_of_dvd_of_lt_two_mul (by omega) (dvd_mul_left _ _) (by omega))

/-- The exact order is 570510422 throughout the closed interval. -/
theorem degree16890 : Plateau 16890 := by
  have hq : Nat.Prime (16890-1) := by norm_num
  apply unit_plateau (by decide) ((isPrimePow_nat_iff _).mpr ⟨_,1,hq,by decide,pow_one _⟩)
  intro a ha hu hd D
  rcases split_classes (t:=30) (r:=563) (by decide) (by norm_num) hq ha hu hd with rfl | ⟨m, hm, hm'⟩
  · -- a = 16889
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    have H := D.incEven 3 5630 16889 0 0 142644495 (by decide) (by decide) (by decide) (by decide)
    simp only [← fastPow_eq] at H
    exact reject (by decide) (by decide) H
  have h : ∀ z : Fin 31, z.val ∣ 30 →
      z.val = 1 ∨ z.val = 2 ∨ z.val = 3 ∨ z.val = 5 ∨ z.val = 6 ∨ z.val = 10 ∨ z.val = 15 ∨ z.val = 30 := by decide
  have hle := Nat.le_of_dvd (by decide : 0 < 30) hm
  rcases hm' with e | e <;> subst a
  · rcases h ⟨m, by omega⟩ hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · -- a = 2
      let : Fact (Nat.Prime 17) := ⟨by decide⟩
      have H := D.quotient 17
      simp only [← fastPow_eq] at H
      exact reject (by decide) (by decide) H
    · -- a = 3
      let : Fact (Nat.Prime 3) := ⟨by decide⟩
      have H := D.incOdd 3 5630 1 0 0 190170142 (by decide) (by decide) (by decide) (by decide)
      simp only [← fastPow_eq] at H
      exact reject (by decide) (by decide) H
    · -- a = 5
      let : Fact (Nat.Prime 3) := ⟨by decide⟩
      have H := D.incEven 3 5630 5 0 0 171153129 (by decide) (by decide) (by decide) (by decide)
      simp only [← fastPow_eq] at H
      exact reject (by decide) (by decide) H
    · -- a = 6
      let : Fact (Nat.Prime 11) := ⟨by decide⟩
      have H := D.quotient 11
      simp only [← fastPow_eq] at H
      exact reject (by decide) (by decide) H
    · -- a = 10
      let : Fact (Nat.Prime 7) := ⟨by decide⟩
      have H := D.quotient 7
      simp only [← fastPow_eq] at H
      exact reject (by decide) (by decide) H
    · -- a = 15
      let : Fact (Nat.Prime 3) := ⟨by decide⟩
      have H := D.quotOdd (by decide) 3 625 5 1 0 9508508 (by decide) (by decide) (by decide) (by decide)
      simp only [← fastPow_eq] at H
      exact reject (by decide) (by decide) H
    · -- a = 30
      let : Fact (Nat.Prime 11) := ⟨by decide⟩
      have H := D.quotient 11
      simp only [← fastPow_eq] at H
      exact reject (by decide) (by decide) H
  · rcases h ⟨m, by omega⟩ hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- a = 563
      let : Fact (Nat.Prime 5) := ⟨by decide⟩
      have H := D.incEven 5 3378 563 0 0 142881222 (by decide) (by decide) (by decide) (by decide)
      simp only [← fastPow_eq] at H
      exact reject (by decide) (by decide) H
    · -- a = 1126
      let : Fact (Nat.Prime 13) := ⟨by decide⟩
      have H := D.quotient 13
      simp only [← fastPow_eq] at H
      exact reject (by decide) (by decide) H
    · -- a = 1689
      let : Fact (Nat.Prime 3) := ⟨by decide⟩
      have H := D.incOdd 3 5630 563 0 0 142712895 (by decide) (by decide) (by decide) (by decide)
      simp only [← fastPow_eq] at H
      exact reject (by decide) (by decide) H
    · -- a = 2815
      let : Fact (Nat.Prime 3) := ⟨by decide⟩
      have H := D.incEven 3 5630 2815 0 0 142679680 (by decide) (by decide) (by decide) (by decide)
      simp only [← fastPow_eq] at H
      exact reject (by decide) (by decide) H
    · -- a = 3378
      let : Fact (Nat.Prime 13) := ⟨by decide⟩
      have H := D.quotient 13
      simp only [← fastPow_eq] at H
      exact reject (by decide) (by decide) H
    · -- a = 5630
      let : Fact (Nat.Prime 11) := ⟨by decide⟩
      have H := D.quotient 11
      simp only [← fastPow_eq] at H
      exact reject (by decide) (by decide) H
    · -- a = 8445
      let : Fact (Nat.Prime 5) := ⟨by decide⟩
      have H := D.incOdd 5 3378 1689 0 0 142648717 (by decide) (by decide) (by decide) (by decide)
      simp only [← fastPow_eq] at H
      exact reject (by decide) (by decide) H
    · -- a = 16890
      let : Fact (Nat.Prime 3) := ⟨by decide⟩
      have H := D.incOdd 3 5630 5630 0 0 142644495 (by decide) (by decide) (by decide) (by decide)
      simp only [← fastPow_eq] at H
      exact reject (by decide) (by decide) H

end MooreArithmetic
