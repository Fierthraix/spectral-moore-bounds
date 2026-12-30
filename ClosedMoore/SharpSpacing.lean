module

public import SharpSpectrum

/-!
# Forbidden orders near twice the squared degree
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]


omit [DecidableEq V] in
theorem discrete_gap (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hd : 17 ≤ d) (hg : G.IsRegularOfDegree d)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt d)) :
    Fintype.card V = 2*d^2 ∨ Fintype.card V+2 = 2*d^2 ∨
      ∃ a : ℕ, d ≤ a^2 ∧ Fintype.card V + 2*a ≤ 2*d^2 := by
  have hd' : d*(d-1)+d = d^2 := by
    nlinarith [congrArg (d * ·) (Nat.sub_add_cancel (by omega : 1 ≤ d))]
  by_cases hn : 2*(d*(d-1)) < Fintype.card V
  · obtain ⟨z,hz,hu,hdiv,he⟩ := order_spectrum G d hd hg hs hn
    by_cases h0 : d = z
    · exact Or.inl (by omega)
    by_cases h1 : d = z+1
    · exact Or.inr (Or.inl (by omega))
    let a := d-z
    have ha : 2 ≤ a := by unfold a; omega
    have hx : d = z+a := by unfold a; omega
    have hy : d*(d-1) = z*(d+a-1) + a*(a-1) := by
      have hb : d+a-1 = d+(a-1) := by omega
      rw [hb]
      have hc : d-1 = z+(a-1) := by omega
      rw [hc]
      nlinarith [congrArg (· * (a-1)) hx]
    have ht : z ∣ a*(a-1) := by
      rw [hy] at hdiv
      simpa using Nat.dvd_sub hdiv (dvd_mul_right z (d+(a:ℕ)-1))
    have hb := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) ht
    have hf : a*(a-1)+a = a^2 := by
      nlinarith [congrArg (a * ·) (Nat.sub_add_cancel (by omega : 1 ≤ a))]
    exact Or.inr (Or.inr ⟨a,by omega,by omega⟩)
  · exact Or.inr (Or.inr ⟨d,by nlinarith,by omega⟩)

end
end SharpMoore
