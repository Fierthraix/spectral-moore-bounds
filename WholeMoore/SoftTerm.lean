module

public import CubeBound

/-!
# Fractional local exclusions via multiaffine interpolation
-/

@[expose] public section
namespace MooreDensity.Soft
noncomputable section


open Finset
open scoped Classical

def pureTerm (s t : Finset ℕ) (p : ℕ) (g b : ℝ) : ℝ :=
  (if p ∈ s then (g-b)/(1-g) else 1) * (if p ∈ t then (g-b)/(1-g) else 1)

def aff (s t : Finset ℕ) (p : ℕ) (g b : ℝ) : ℝ :=
  (1-b)*pureTerm s t p g 0 + b*pureTerm s t p g 1

def pair (g B : ℕ → ℝ) (i : PairIndex) : ℝ :=
  ∏ p ∈ support i, aff i.1 i.2 p (g p) (B p)

def survive (P : Finset ℕ) (B : ℕ → ℝ) := ∏ p ∈ P, (1-B p)

def mass (P : Finset ℕ) (g : ℕ → ℝ) (D : ℕ) (B : ℕ → ℝ) :=
  ∑ i ∈ pairs P D, pair g B i

theorem aff_bit (s t : Finset ℕ) (p : ℕ) (g b : ℝ) (hb : b=0 ∨ b=1) :
    aff s t p g b = pureTerm s t p g b := by
  rcases hb with rfl|rfl <;> simp [aff]

theorem aff_bound (s t : Finset ℕ) (p : ℕ) (g b : ℝ) (hg : 0 ≤ g ∧ g ≤ 1/2)
    (hb : 0 ≤ b ∧ b ≤ 1) : |aff s t p g b| ≤ 1 := by
  have h (x : ℝ) (hx : x=0 ∨ x=1) : |(g-x)/(1-g)| ≤ 1 := by
    rw [abs_div,abs_of_pos (by linarith : 0<1-g),div_le_one (by linarith),abs_le]
    rcases hx with rfl|rfl <;> constructor <;> linarith
  have ht (x : ℝ) (hx : x=0 ∨ x=1) : |pureTerm s t p g x| ≤ 1 := by
    unfold pureTerm
    rw [abs_mul]
    refine (mul_le_mul (show |ite _ _ _| ≤ (1:ℝ) from ?_) (show |ite _ _ _| ≤ (1:ℝ) from ?_) (abs_nonneg _) zero_le_one).trans (by simp)
    all_goals split <;> first | exact h x hx | simp
  unfold aff
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hb.1,abs_of_nonneg (sub_nonneg.mpr hb.2)]
  nlinarith [ht 0 (.inl rfl),ht 1 (.inr rfl)]

theorem pair_bound {P : Finset ℕ} {D : ℕ} {g B : ℕ → ℝ} {i : PairIndex}
    (hi : i ∈ pairs P D) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1/2)
    (hb : ∀ p ∈ P, 0 ≤ B p ∧ B p ≤ 1) :
    |pair g B i| ≤ 1 := by
  rw [pair,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun p hp =>
    aff_bound _ _ _ _ _ (hg p (support_sub hi hp)) (hb p (support_sub hi hp))

end
end MooreDensity.Soft

