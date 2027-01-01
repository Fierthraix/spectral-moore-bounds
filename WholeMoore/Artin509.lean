module

public import ArtinValue

@[expose] public section
noncomputable section
namespace MooreDensity
open Finset Filter
open scoped Topology

private def topTerm (N : ℕ) : ℕ := ∏ p ∈ artinPrimes N, (p*(p-1)-1)
private def bottomTerm (N : ℕ) : ℕ := ∏ p ∈ artinPrimes N, p*(p-1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem check509 :
    37368 * 2 * 1018 * bottomTerm 509 < 100000 * 1017 * topTerm 509 := by
  decide +kernel

end MooreDensity
end
