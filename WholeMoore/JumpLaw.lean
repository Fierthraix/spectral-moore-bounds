module

public import Reduction
public import SquareVariation
public import ListDensity

/-!
# An upper bound for any family of intermediate jumps
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open Filter Finset
open scoped Classical Topology

def rootEvent (P : ℕ → Prop) (q : ℕ) : Prop :=
  ∃ d : ℕ, Odd d ∧ P d ∧ q ∈ exactSquareSet d q

theorem rootRatio_eq (P : ℕ → Prop) (X : ℕ) :
    primeRatio (rootEvent P) X = ((rootFamily P X).card:ℝ)/X.primeCounting := by
  have he : X.primesLE.filter (rootEvent P) = rootFamily P X := by
    ext q
    simp only [rootFamily,mem_filter,rootEvent]
    apply and_congr_right
    intro h
    have hq := (Nat.mem_primesLE.mp h).1
    simp only [mem_exactSquareSet,hq,le_refl,true_and]
  rw [primeRatio,he]

/-- A set of nontrivial class sizes pulls back to a set of possible
largest odd square divisors. -/
def rootCover (S : ℕ → Prop) (d : ℕ) : Prop :=
  ∃ r : ℕ, 1<r ∧ r ∣ d ∧ S (r^2)

theorem jump_law (S : ℕ → Prop) :
    limsup (primeRatio (fun q => ∃ a, S a ∧ classJump a q)) atTop ≤
      rootSubmass (rootCover S) := by
  have hl : Tendsto (primeRatio (rootEvent (rootCover S))) atTop
      (𝓝 (rootSubmass (rootCover S))) :=
    (root_family_density _).congr fun X => (rootRatio_eq _ X).symm
  rw [← hl.limsup_eq]
  apply transfer_upper
  rintro q hp h he ⟨a,hS,hj⟩
  obtain ⟨ho,⟨r,hr⟩,hd⟩ := classJump_forces hp h he hj
  have h4 : 4 ∣ q+1 := dvd_trans (dvd_mul_right _ _) hd
  obtain ⟨d,hdo,hdq⟩ := exists_exact_square
    (Nat.mem_primesLE.mpr (show q ≤ q ∧ q.Prime from ⟨le_rfl,hp⟩)) (by omega)
  have hor : Odd r := ho.of_dvd_nat (show r ∣ a by rw [hr]; exact dvd_mul_right _ _)
  have hgt := hj.1
  rw [← sq] at hr
  have hrq : r^2 ∣ q+1 := hr ▸ (dvd_trans (dvd_mul_left _ 4) hd : a ∣ q+1)
  exact ⟨d,hdo,⟨r,by nlinarith,exact_square_dvd hdq hor hrq,hr ▸ hS⟩,hdq⟩

end
end MooreDensity

