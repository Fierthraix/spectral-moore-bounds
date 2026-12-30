module

public import NewDegrees
public import Applications
public import Binary35
public import CubeFamily
public import ThirtyTimes
public import EvenCertificate
public import ThinSequence
public import ExceptionalOrders
/-!
# New maxima, with the sorted adjacency eigenvalue and all equality cases
-/

@[expose] public section
namespace MooreArithmetic
noncomputable section
open Matrix SharpMoore SharpMoore.General


open MooreGap ProjectiveMoore SimpleGraph

def binaryDegrees : List ℕ := [2^35+1,2^49+1,2^67+1,2^73+1]

theorem valid_binary : Verified binaryDegrees := by
  intro k hk
  simp only [binaryDegrees,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · exact ⟨by decide,binary35⟩
  · exact ⟨by decide,binary49⟩
  · exact ⟨by decide,binary67⟩
  · exact ⟨by decide,binary73⟩

def degrees : List ℕ := verifiedDegrees ++ (additional ++ binaryDegrees)

theorem valid_degrees : Verified degrees := by
  have h : Verified verifiedDegrees := by
    have hf : ∀ i ∈ verifiedDegrees, 17 ≤ i := by decide
    exact fun i hi => ⟨hf i hi,verified_plateau i hi⟩
  exact h.append (valid_additional.append valid_binary)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem count_degrees :
    additional.length = 354 ∧ degrees.length = 422 ∧ degrees.Nodup := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  have h₀ : ∀ i ∈ verifiedDegrees, i < 13000 ∨ i%2 = 1 := by decide +kernel
  have h₁ : ∀ i ∈ additional, 13000 ≤ i ∧ i%2 = 0 := by decide +kernel
  have h₂ : ∀ i ∈ binaryDegrees, i%2 = 1 := by decide +kernel
  have h₃ : ∀ i ∈ verifiedDegrees, ∀ j ∈ binaryDegrees, i ≠ j := by decide +kernel
  have h₄ : additional.Nodup := (List.isChain_iff_pairwise.mp
    (show List.IsChain (· < ·) additional by decide +kernel)).nodup
  refine List.nodup_append.mpr ⟨count_verified.2,List.nodup_append.mpr
    ⟨h₄,by decide,?_⟩,?_⟩
  · intro a ha b hb
    have := h₁ a ha
    have := h₂ b hb
    omega
  · intro a ha b hb
    rcases List.mem_append.mp hb with h|h
    · have := h₀ a ha
      have := h₁ b h
      omega
    · exact h₃ a ha b h

theorem maxima {k : ℕ} (hk : k ∈ degrees)
    {b : ℝ} (hl : Real.sqrt ((k:ℝ)-1) ≤ b) (hu : b ≤ Real.sqrt k) :
    IsGreatest (sortedOrders k b) (2*(k*(k-1)+1)) := by
  obtain ⟨hk',hp⟩ := valid_degrees k hk
  exact sorted_plateau (by omega) hp hl hu

theorem endpoints {k : ℕ} (hk : k ∈ degrees) :
    IsGreatest (sortedOrders k (Real.sqrt k)) (2*(k*(k-1)+1)) :=
  maxima hk (Real.sqrt_le_sqrt (by linarith)) le_rfl

/-- A maximizer, with optimality stated against the entire set of graph
orders, is precisely an incidence graph of a projective plane. -/
theorem all_maximizers {k : ℕ} (hk : k ∈ degrees)
    {b : ℝ} (hl : Real.sqrt ((k:ℝ)-1) ≤ b) (hu : b ≤ Real.sqrt k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 1 < Fintype.card V) :
    (G.Connected ∧ G.IsRegularOfDegree k ∧ (adjHermitian G).eigenvalues₀ ⟨1,hn⟩ ≤ b ∧
      IsGreatest (sortedOrders k b) (Fintype.card V)) ↔ ∃ P L, ProjectiveDesign G k P L := by
  rw [← equality_iff G hn (valid_degrees k hk).1 hl hu]
  have hm := maxima hk hl hu
  have h : IsGreatest (sortedOrders k b) (Fintype.card V) ↔
      Fintype.card V = 2*(k*(k-1)+1) := ⟨fun h => h.unique hm,fun h => h.symm ▸ hm⟩
  rw [h]

end
end MooreArithmetic

