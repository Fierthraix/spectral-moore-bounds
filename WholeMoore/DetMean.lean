module

public import DetCount
public import DetParam

/-! Exact local mean for either orientation and any choice of base-dependent seed. -/

@[expose] public section

namespace MooreDensity.DetBox

open Finset

theorem bad_mean (flip : Bool) (e n : ℤ) (f g : ℕ → ℕ → ℤ)
    (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2)
    (he : e=1 ∨ e= -1) (hn : n=1 ∨ n= -1) :
    (∑ r ∈ range (p^2),∑ s ∈ range (p^2),∑ t ∈ range (p^2),
      badIndicator flip e n f g r s t p) = ((p^2:ℕ):ℝ)^3 * badDensity p := by
  let : Fact p.Prime := ⟨hp⟩
  have he' : (e:ZMod p) ≠ 0 := by rcases he with rfl|rfl <;> simp
  have hn' : (n:ZMod p) ≠ 0 := by rcases hn with rfl|rfl <;> simp
  have hrow (r : ℕ) : (∑ s ∈ range (p^2),∑ t ∈ range (p^2),
        badIndicator flip e n f g r s t p) =
      ∑ s : R p, ∑ a : R p, ∑ b : R p, atRow flip e n p r s a b := by
    simp only [bad_sum]
    exact range_sum p (fun s => ∑ a : R p, ∑ b : R p, atRow flip e n p r s a b)
  simp only [hrow]
  rw [range_sum p (fun r => ∑ s : R p, ∑ a : R p, ∑ b : R p,
        atRow flip e n p r s a b),← weight_sum p e n h2 he' hn']
  cases flip
  · rfl
  · let F (z w : R p × R p) := weight e n p w.1 w.2 z.1 z.2
    have sw : (∑ z, ∑ w, F z w) = ∑ w, ∑ z, F z w := sum_comm
    simp only [Fintype.sum_prod_type] at sw
    exact sw

end MooreDensity.DetBox
