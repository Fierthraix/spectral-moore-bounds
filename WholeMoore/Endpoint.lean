module

public import ExceptionalSet

/-!
# Exact spectral Moore maxima along a positive proportion of prime predecessors
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open SharpMoore SharpMoore.General SimpleGraph MooreGap ProjectiveMoore Filter Asymptotics
open scoped Classical Topology

/-- Exceptions among the prime orders 1 mod 4 are negligible on the prime scale. -/
theorem exceptional_count :
    (fun X : ℕ => ((primeExceptions Exact X).card : ℝ)) =o[atTop]
      (fun X : ℕ => (X:ℝ)/Real.log X) :=
  prime_little sparse_failure

/-- Conditional proportion within that progression. -/
theorem progression_density :
    Tendsto (fun X : ℕ => ((primeSuccesses Exact X).card : ℝ) /
      ((X.primesLE.filter (fun q => q%4=1)).card:ℝ)) atTop (𝓝 1) :=
  prime_progression_ratio sparse_failure

/-- Proportion of all primes supplied by the progression. -/
theorem contribution :
    Tendsto (fun X : ℕ => ((primeSuccesses Exact X).card : ℝ) / X.primeCounting)
      atTop (𝓝 (1/2)) :=
  prime_ratio sparse_failure

/-- No claim is made here that other prime orders have density zero. -/
theorem lower_density :
    (1:ℝ)/2 ≤ liminf (fun X : ℕ =>
      ((X.primesLE.filter (fun q => Exact (q+1))).card:ℝ) / X.primeCounting) atTop :=
  prime_lower sparse_failure

/-- Infinitely many intervals have the projective-plane value as the actual maximum. -/
theorem infinite_exact :
    Set.Infinite {q : ℕ | q.Prime ∧ q%4=1 ∧ ∀ b : ℝ, Real.sqrt q ≤ b →
      b ≤ Real.sqrt (q+1) → IsGreatest (sortedOrders (q+1) b) (2*(q^2+q+1))} := by
  apply (prime_infinite sparse_failure).mono
  rintro q ⟨hq,hc,_,hm⟩
  refine ⟨hq,hc,fun b hl hu => ?_⟩
  have h₁ : (↑(q+1:ℕ):ℝ)-1 = q := by push_cast; ring
  have h₂ : (q+1)*(q+1-1:ℕ)+1 = q^2+q+1 := by rw [Nat.add_sub_cancel]; ring
  rw [← h₂]
  exact hm b (by rw [h₁]; exact hl) (by push_cast; exact hu)

/-- For every successful degree the optimizers are exactly projective designs. -/
theorem maximizers {k : ℕ} (h : Exact k) {b : ℝ}
    (hl : Real.sqrt ((k:ℝ)-1) ≤ b) (hu : b ≤ Real.sqrt k)
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 < Fintype.card V) :
    (G.Connected ∧ G.IsRegularOfDegree k ∧ (adjHermitian G).eigenvalues₀ ⟨1,hn⟩ ≤ b ∧
      IsGreatest (sortedOrders k b) (Fintype.card V)) ↔ ∃ P L, ProjectiveDesign G k P L := by
  rw [← equality_iff G hn h.1 hl hu]
  have he := h.2 b hl hu
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun H => H.unique he,fun e => e.symm ▸ he⟩

end
end MooreDensity

