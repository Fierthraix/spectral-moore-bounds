module

public import JumpBounds

/-!
# Finite collections of admissible maximum orders over prime predecessors
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open SharpMoore.General Finset Filter
open scoped Classical Topology

/-- A finite list of allowed nontrivial square roots for the class size.
The lower and upper plane values are always retained as alternatives. -/
def candidates (D : Finset ℕ) (k : ℕ) : Prop :=
  Restricted k ∧ ∀ n, IsGreatest (sortedOrders k (Real.sqrt k)) n →
    n = 2*k^2 ∨ n = planeSize k ∨
      ∃ r : ℕ, 1 < r ∧ Odd r ∧ (∃ d ∈ D, r ∣ d) ∧ r^2 ∣ k ∧ n = 2*(k*(k-1)+r^2)

def threeValues (k : ℕ) : Prop :=
  Restricted k ∧ ∀ n, IsGreatest (sortedOrders k (Real.sqrt k)) n →
    n = 2*k^2 ∨ n = planeSize k ∨ n = planeSize k + 16

theorem candidates_of_maximal {D : Finset ℕ} {k d : ℕ} (h : Restricted k)
    (hd : d ∈ D) (he : ∀ r : ℕ, Odd r → r^2 ∣ k → r ∣ d) :
    candidates D k := by
  refine ⟨h,fun n hn => ?_⟩
  rcases h.shape hn with h₁|h₂|⟨a,ha,_,ho,⟨r,hr⟩,hdv,heq⟩
  · exact Or.inl h₁
  · exact Or.inr (Or.inl h₂)
  have hor : Odd r := ho.of_dvd_nat (show r ∣ a by rw [hr]; exact dvd_mul_right _ _)
  rw [← sq] at hr
  subst a
  have hgt : 1 < r := by nlinarith
  exact Or.inr (Or.inr ⟨r,hgt,hor,⟨d,hd,he r hor hdv⟩,hdv,heq⟩)

theorem Exact.candidates {k : ℕ} (h : Exact k) (D : Finset ℕ) :
    candidates D k := by
  refine ⟨h.restrict,fun _ hn => Or.inr (Or.inl ?_)⟩
  exact hn.unique (h.2 _ (Real.sqrt_le_sqrt (by linarith)) le_rfl)

theorem three_of_candidates {k : ℕ} (h : candidates {1,3} k) : threeValues k := by
  refine ⟨h.1,fun n hn => ?_⟩
  rcases h.2 n hn with h₁|h₂|⟨r,hg,_,⟨d,hd,hr⟩,_,he⟩
  · exact Or.inl h₁
  · exact Or.inr (Or.inl h₂)
  simp only [mem_insert,mem_singleton] at hd
  have h3 : r = 3 := by
    rcases hd with rfl|rfl
    · exact False.elim (hg.ne' (Nat.eq_one_of_dvd_one hr))
    · exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hr).resolve_left hg.ne'
  right
  right
  rw [he,h3,planeSize]
  omega

end
end MooreDensity

