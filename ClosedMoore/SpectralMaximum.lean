module

public import AffinePlaneBound
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Exact solution to spectral Moore Problem 5.1 at prime-power degrees at least nine
-/

@[expose] public section
namespace AffineMoore
noncomputable section
open Finset SimpleGraph Matrix MooreGap Sum

variable {K : Type} [Field K]

/-- Orders attained by connected regular simple graphs at the square-root cutoff. -/
def orders (d : ℕ) : Set ℕ := {n | ∃ (V : Type) (_ : Fintype V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    G.Connected ∧ G.IsRegularOfDegree d ∧
    SecondAtMost (G.adjMatrix ℝ) (Real.sqrt d) ∧ Fintype.card V = n}

theorem field_example (K : Type) [Field K] [Fintype K] :
    2*(Fintype.card K)^2 ∈ orders (Fintype.card K) := by
  classical
  exact ⟨Site K,inferInstance,incidence K,inferInstance,connected K,regular,eigen_bound,
    by simp [Site,Fintype.card_sum,Fintype.card_prod,sq,two_mul]⟩

theorem prime_power_lower {d : ℕ} (hp : IsPrimePow d) : 2*d^2 ∈ orders d := by
  obtain ⟨p,m,hprime,hm,rfl⟩ := (isPrimePow_nat_iff _).mp hp
  let : Fact p.Prime := ⟨hprime⟩
  let := Fintype.ofFinite (GaloisField p m)
  have he := GaloisField.card p m hm.ne'
  rw [Nat.card_eq_fintype_card] at he
  rw [← he]
  exact field_example _

theorem universal_upper {n d : ℕ} (hd : 9 ≤ d) (hn : n ∈ orders d) : n ≤ 2*d^2 := by
  obtain ⟨V,hv,G,he,hc,hg,hs,rfl⟩ := hn
  let := hc.nonempty
  exact SharpMoore.square_root_order G d hd hg hs

/-- The exact extremal value, including attainment and the universal upper bound. -/
theorem spectral_moore_5_1 {d : ℕ} (hd : 9 ≤ d) (hp : IsPrimePow d) :
    IsGreatest (orders d) (2*d^2) :=
  ⟨prime_power_lower hp,fun _ hn => universal_upper hd hn⟩

end
end AffineMoore
