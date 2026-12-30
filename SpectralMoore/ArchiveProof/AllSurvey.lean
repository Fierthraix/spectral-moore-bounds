module

public import SurveyList
/-!
# The original survey and the additional certificates, checked together
-/

@[expose] public section
namespace MooreArithmetic.Archive
noncomputable section
open Matrix SharpMoore SharpMoore.General


open MooreGap ProjectiveMoore SimpleGraph

theorem survey_count :
    listSurvey.length = 18944 ∧ listSurvey.Nodup ∧
      ∀ k ∈ listSurvey, 17 ≤ k ∧ k ≤ 1000000 := by
  refine ⟨okSurvey.size,okSurvey.unique,?_⟩
  intro k hk
  obtain ⟨hl,hu⟩ := okSurvey.inside k hk
  omega

theorem survey_maxima {k : ℕ} (hk : k ∈ listSurvey)
    {b : ℝ} (hl : Real.sqrt ((k:ℝ)-1) ≤ b) (hu : b ≤ Real.sqrt k) :
    IsGreatest (sortedOrders k b) (2*(k*(k-1)+1)) := by
  obtain ⟨hk',hp⟩ := okSurvey.sound k hk
  exact sorted_plateau (by omega) hp hl hu

theorem survey_endpoints {k : ℕ} (hk : k ∈ listSurvey) :
    IsGreatest (sortedOrders k (Real.sqrt k)) (2*(k*(k-1)+1)) :=
  survey_maxima hk (Real.sqrt_le_sqrt (by linarith)) le_rfl

/-- A maximizer, with optimality stated against the entire set of graph
orders, is precisely an incidence graph of a projective plane. -/
theorem survey_maximizers {k : ℕ} (hk : k ∈ listSurvey)
    {b : ℝ} (hl : Real.sqrt ((k:ℝ)-1) ≤ b) (hu : b ≤ Real.sqrt k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 1 < Fintype.card V) :
    (G.Connected ∧ G.IsRegularOfDegree k ∧ (adjHermitian G).eigenvalues₀ ⟨1,hn⟩ ≤ b ∧
      IsGreatest (sortedOrders k b) (Fintype.card V)) ↔ ∃ P L, ProjectiveDesign G k P L := by
  rw [← equality_iff G hn (okSurvey.sound k hk).1 hl hu]
  have hm := survey_maxima hk hl hu
  have h : IsGreatest (sortedOrders k b) (Fintype.card V) ↔
      Fintype.card V = 2*(k*(k-1)+1) := ⟨fun h => h.unique hm,fun h => h.symm ▸ hm⟩
  rw [h]

end
end MooreArithmetic.Archive

