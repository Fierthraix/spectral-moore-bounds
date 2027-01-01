module

public import GeneralBlock
public import PartitionDefs

/-! Equal cells inside each twin class, respected by every matching. -/

@[expose] public section

namespace MooreDensity

open SharpMoore SimpleGraph

structure CompatibleCells {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) where
  cell : V → Finset V
  self : ∀ i, i ∈ cell i
  same : ∀ i j, j ∈ cell i → cell j = cell i
  sub : ∀ i, cell i ⊆ twins G i
  size : ∀ i, (cell i).card = r
  balanced : ∀ i j, (cell i ∩ G.neighborFinset j).card = (cell j ∩ G.neighborFinset i).card

end MooreDensity
