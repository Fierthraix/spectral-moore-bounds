module

public import PartitionAP
public import JumpDensity

/-! A bounded nonsquare partition has zero density among prime predecessors. -/

@[expose] public section
namespace MooreDensity
open Filter Asymptotics Boundary
open scoped Topology

theorem sparse_primeRatio {F : ℕ → Prop} (h : Sparse (fun m => F (2*m))) :
    Tendsto (primeRatio (fun q => F (q+1))) atTop (𝓝 0) := by
  classical
  have hπ : (fun X : ℕ => (X:ℝ)/Real.log X) ~[atTop] (fun X : ℕ => (X.primeCounting:ℝ)) := by
    simpa only [Function.comp_def,Nat.floor_natCast] using
      Nat.isEquivalent_primeCounting.symm.comp_tendsto tendsto_natCast_atTop_atTop
  have hc := all_prime_little (F := fun k => ¬F k)
    (h.mono (fun m hm => not_not.mp hm.2)) (h.mono (fun m hm => not_not.mp hm.2))
  have ht := (hc.trans_isEquivalent hπ).tendsto_div_nhds_zero
  apply ht.congr
  intro X
  simp only [primeRatio, allPrimeExceptions, not_not]

theorem partition_ratio (T : ℕ) :
    Tendsto (primeRatio (fun q => ∃ a ≤ T, 0 < a ∧ ∃ c ≤ a, Odd c ∧ ¬IsSquare c ∧
      partitionResidues a c (q+1))) atTop (𝓝 0) :=
  sparse_primeRatio (F := fun k => ∃ a ≤ T, 0 < a ∧ ∃ c ≤ a, Odd c ∧ ¬IsSquare c ∧
    partitionResidues a c k) (partition_sparse_bounded T)

end MooreDensity

