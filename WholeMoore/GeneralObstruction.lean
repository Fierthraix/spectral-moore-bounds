module

public import GeneralBlock
public import GeneralResidue
public import TestsOnly

/-!
# Arithmetic obstructions above the projective-plane order

For each degree k ≥ 17, every order larger than 2(k(k-1)+1) forces a nontrivial
class size a dividing k(k-1). The resulting incidence matrices force all
families of arithmetic tests, with b = k(k-1)/a+1 classes on each side.
-/

@[expose] public section
namespace SharpMoore.General
open SimpleGraph MooreGap

variable {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
  [DecidableRel G.Adj] {k : ℕ}

/-- The arithmetic tests apply also at equality and, for 9 ≤ k < 17, at
orders at least 2k². -/
theorem near_tests (hk : 9 ≤ k) (hh : 2*k^2 ≤ Fintype.card V ∨ 17 ≤ k)
    (hg : G.IsRegularOfDegree k) (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt k))
    (hn : 2*(k*(k-1)) < Fintype.card V) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ k ∧ a ∣ k*(k-1) ∧
      Fintype.card V = 2*(k*(k-1)+a) ∧ Tests k a (k*(k-1)/a+1) := by
  classical
  have he : 2*(k:ℝ)*((k:ℝ)-1) < Fintype.card V := by
    rw [mul_assoc,← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ k)]
    exact_mod_cast hn
  have hp : 0 < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < k by omega))
  have h : Setup G k (Real.sqrt k) := ⟨hg,hs,he,hk,Real.sq_sqrt (by positivity),hp⟩
  let x := Classical.arbitrary V
  obtain ⟨a,ha,hu,hd,hv,ht⟩ := defect h hh x
  refine ⟨a,ha,hu,hd,hv,?_⟩
  let b := k*(k-1)/a+1
  have hb : b*a = k*(k-1)+a := by
    unfold b
    rw [Nat.add_mul,Nat.div_mul_cancel hd,one_mul]
  have hb' : 1 < b := by
    have hn' : 0 < k*(k-1) := Nat.mul_pos (by omega) (by omega)
    by_contra! hle
    have := Nat.mul_le_mul_right a hle
    rw [one_mul] at this
    omega
  obtain ⟨D⟩ := configuration h hh x ha ht hv hb
  have ht' := D.tests (by omega) ha (Fintype.card_fin _) (by rw [Fintype.card_fin]; exact hb')
    (by rw [Fintype.card_fin]; exact hb)
  rwa [Fintype.card_fin] at ht'

/-- A graph larger than the projective-plane order forces a nontrivial class size. -/
theorem large_tests (hk : 17 ≤ k) (hg : G.IsRegularOfDegree k)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt k))
    (hn : 2*(k*(k-1)+1) < Fintype.card V) :
    ∃ a : ℕ, 1 < a ∧ a ≤ k ∧ a ∣ k*(k-1) ∧
      Fintype.card V = 2*(k*(k-1)+a) ∧ Tests k a (k*(k-1)/a+1) := by
  obtain ⟨a,_,hu,hd,hv,ht⟩ := near_tests G (by omega) (Or.inr hk) hg hs (by omega)
  exact ⟨a,by omega,hu,hd,hv,ht⟩

/-- An arithmetic exclusion for every nontrivial divisor gives a graph order bound. -/
theorem order_bound (hk : 17 ≤ k) (hg : G.IsRegularOfDegree k)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt k))
    (hex : ∀ a : ℕ, 1 < a → a ≤ k → a ∣ k*(k-1) → ¬Tests k a (k*(k-1)/a+1)) :
    Fintype.card V ≤ 2*(k*(k-1)+1) := by
  by_contra! hn
  obtain ⟨a,ha,hu,hd,_,ht⟩ := large_tests G hk hg hs hn
  exact hex a ha hu hd ht

end SharpMoore.General
