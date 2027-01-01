module

public import SupportCount
public import SquareDistribution

/-!
# A distribution theorem for finite lists of possible maxima
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open Finset Filter
open scoped Classical Topology

theorem density_from_roots (D : Finset ℕ) (ho : ∀ d ∈ D, Odd d)
    {F : ℕ → Prop} (h : ∀ k, candidates D k → F k) :
    (1:ℝ)/2 + ∑ d ∈ D, rho d ≤ liminf (primeRatio (fun q => F (q+1))) atTop :=
  from_list_mass D h (roots_density D ho)

/-- A general lower bound for a finite collection of possible class sizes. -/
theorem candidate_density (D : Finset ℕ) (ho : ∀ d ∈ D, Odd d) :
    (1:ℝ)/2 + ∑ d ∈ D, rho d ≤
      liminf (primeRatio (fun q => candidates D (q+1))) atTop :=
  density_from_roots D ho fun _ h => h

/-- In particular, the only possible maximum orders in this family are
2k², the plane value and the plane value plus 16. -/
theorem three_density :
    (94:ℝ)/100 < liminf (primeRatio (fun q => threeValues (q+1))) atTop := by
  have ho : ∀ d ∈ ({1,3} : Finset ℕ), Odd d := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl <;> simp [Nat.odd_iff]
  apply lt_of_lt_of_le _ (density_from_roots {1,3} ho fun _ => three_of_candidates)
  rw [sum_insert (by decide),sum_singleton,rho_one,← add_assoc]
  exact rho_three_lower

theorem growing_lists :
    Tendsto (fun Y : ℕ => liminf (primeRatio
      (fun q => candidates (oddThrough Y) (q+1))) atTop) atTop (𝓝 1) := by
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub residual_tendsto
  rw [sub_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
  · intro Y
    have h := candidate_density (oddThrough Y) (fun _ hd => (mem_filter.mp hd).2)
    unfold residual
    linarith
  · intro Y
    apply liminf_le_of_le (primeRatio_lower _)
    intro b hb
    obtain ⟨X,hX⟩ := hb.exists
    apply hX.trans
    unfold primeRatio
    apply div_le_one_of_le₀ _ (by positivity)
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Nat.cast_le.mpr (card_filter_le _ _)

end
end MooreDensity

