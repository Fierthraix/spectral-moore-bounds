module

public import AllSurvey
public import Overview
/-!
# An explicit family of 18,952 distinct degrees and all their maximizing graphs
-/

@[expose] public section
namespace MooreArithmetic.Combined
noncomputable section
open Matrix SharpMoore SharpMoore.General


open SimpleGraph MooreGap ProjectiveMoore

def large : List ℕ :=
  [2^31+1,2^35+1,2^43+1,2^49+1,2^61+1,2^67+1,2^73+1,2^79+1]

def covered := Archive.listSurvey ++ large

theorem covered_count : covered.length = 18952 ∧ covered.Nodup := by
  obtain ⟨hl,hd,hb⟩ := Archive.survey_count
  constructor
  · rw [covered,List.length_append,hl]
    rfl
  · refine List.nodup_append.mpr ⟨hd,by decide,?_⟩
    have h : ∀ k ∈ large, 1000000 < k := by decide
    intro i hi j hj
    exact ne_of_lt (lt_of_le_of_lt (hb i hi).2 (h j hj))

theorem covered_valid : MooreArithmetic.Verified covered := by
  have hL : ∀ i ∈ large, i ∈ verifiedDegrees ∨ i ∈ binaryDegrees := by decide +kernel
  intro k hk
  rcases List.mem_append.mp hk with h|h
  · exact Archive.okSurvey.sound k h
  · apply MooreArithmetic.valid_degrees
    exact List.mem_append.mpr ((hL k h).imp id (fun h' => List.mem_append.mpr (.inr h')))

theorem exact_maxima {k : ℕ} (hk : k ∈ covered)
    {b : ℝ} (hl : Real.sqrt ((k:ℝ)-1) ≤ b) (hu : b ≤ Real.sqrt k) :
    IsGreatest (sortedOrders k b) (2*(k*(k-1)+1)) := by
  obtain ⟨hk',hp⟩ := covered_valid k hk
  exact sorted_plateau (by omega) hp hl hu

theorem endpoints {k : ℕ} (hk : k ∈ covered) :
    IsGreatest (sortedOrders k (Real.sqrt k)) (2*(k*(k-1)+1)) :=
  exact_maxima hk (Real.sqrt_le_sqrt (by linarith)) le_rfl

/-- A maximizer, with optimality stated against the entire set of graph
orders, is precisely an incidence graph of a projective plane. -/
theorem all_maximizers {k : ℕ} (hk : k ∈ covered)
    {b : ℝ} (hl : Real.sqrt ((k:ℝ)-1) ≤ b) (hu : b ≤ Real.sqrt k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 1 < Fintype.card V) :
    (G.Connected ∧ G.IsRegularOfDegree k ∧ (adjHermitian G).eigenvalues₀ ⟨1,hn⟩ ≤ b ∧
      IsGreatest (sortedOrders k b) (Fintype.card V)) ↔ ∃ P L, ProjectiveDesign G k P L := by
  rw [← equality_iff G hn (covered_valid k hk).1 hl hu]
  have hm := exact_maxima hk hl hu
  have h : IsGreatest (sortedOrders k b) (Fintype.card V) ↔
      Fintype.card V = 2*(k*(k-1)+1) := ⟨fun h => h.unique hm,fun h => h.symm ▸ hm⟩
  rw [h]

end
end MooreArithmetic.Combined

