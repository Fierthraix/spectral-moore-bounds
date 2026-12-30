module

public import ClosedIntervals
public import PlaneSpectrum
public import OddFamily
public import OddExtra
public import OddLarge
public import Paired
public import EigenJump

/-!
# Exact spectral Moore maxima, with eigenvalues ordered and counted with multiplicity

The cardinality set uses the entry of index one in Mathlib's descending list.
-/

@[expose] public section
namespace SharpMoore.General
noncomputable section
open Matrix SimpleGraph MooreGap ProjectiveMoore


def sortedOrders (k : ℕ) (b : ℝ) : Set ℕ :=
  {n | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
    (G : SimpleGraph W) (_ : DecidableRel G.Adj) (hn : 1 < Fintype.card W),
    G.Connected ∧ G.IsRegularOfDegree k ∧
      (adjHermitian G).eigenvalues₀ ⟨1,hn⟩ ≤ b ∧ Fintype.card W = n}

theorem sorted_eq {k : ℕ} (hk : 2 ≤ k) (b : ℝ) : sortedOrders k b = attainable k b := by
  ext n
  constructor
  · rintro ⟨W,fw,ew,G,dg,hn,hc,hr,hs,he⟩
    have := hc.nonempty
    exact ⟨W,fw,G,dg,hc,hr,(second_iff_sorted (reg_graph _ hr) (adjHermitian G)
      hn (upper_regular G hr)).mpr hs,he⟩
  · rintro ⟨W,fw,G,dg,hc,hr,hs,he⟩
    classical
    have := hc.nonempty
    let i := Classical.arbitrary W
    have hn : 1 < Fintype.card W := by
      have hd : G.degree i < Fintype.card W := degree_lt_card_verts i
      rw [hr i] at hd
      omega
    exact ⟨W,fw,inferInstance,G,dg,hn,hc,hr,(second_iff_sorted (reg_graph _ hr)
      (adjHermitian G) hn (upper_regular G hr)).mp hs,he⟩


theorem sorted_plateau {k : ℕ} (hk : 2 ≤ k) (result : Plateau k)
    {b : ℝ} (hl : Real.sqrt ((k:ℝ)-1) ≤ b) (hu : b ≤ Real.sqrt k) :
    IsGreatest (sortedOrders k b) (2*(k*(k-1)+1)) := by
  rw [sorted_eq hk]
  exact result b hl hu

variable {V : Type} [Fintype V] [DecidableEq V]

theorem equality_iff (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 < Fintype.card V)
    {k : ℕ} {b : ℝ} (hk : 17 ≤ k) (hl : Real.sqrt ((k:ℝ)-1) ≤ b) (hu : b ≤ Real.sqrt k) :
    (G.Connected ∧ G.IsRegularOfDegree k ∧ (adjHermitian G).eigenvalues₀ ⟨1,hn⟩ ≤ b ∧
      Fintype.card V = 2*(k*(k-1)+1)) ↔ ∃ P L, ProjectiveDesign G k P L := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  constructor
  · rintro ⟨_,hg,hs,he⟩
    have ha := (second_iff_sorted (reg_graph G hg) (adjHermitian G)
      hn (upper_regular G hg)).mpr hs
    exact ((design_iff G hk hu).mp ⟨hg,ha,he⟩).1
  · rintro ⟨P,L,D⟩
    obtain ⟨hg,hs,he⟩ := (design_iff G hk hu).mpr ⟨⟨P,L,D⟩,hl⟩
    exact ⟨D.connected,hg,(second_iff_sorted (reg_graph G hg) (adjHermitian G)
      hn (upper_regular G hg)).mp hs,he⟩

def verifiedDegrees : List ℕ := checkedDegrees ++ [8193, 524289, 2147483649, 8796093022209, 2305843009213693953, 604462909807314587353089]

theorem count_verified : verifiedDegrees.length = 64 ∧ verifiedDegrees.Nodup := by
  decide

theorem verified_plateau (k : ℕ) (hk : k ∈ verifiedDegrees) : Plateau k := by
  rcases List.mem_append.mp hk with h|h
  · exact closed_intervals k h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact OddFamily.degree8193
    · exact OddFamily.degree524289
    · exact OddFamily.degree2147483649
    · exact OddExtra.degree8796093022209
    · exact OddFamily.degree2305843009213693953
    · exact OddFamily.degree604462909807314587353089

theorem verified_maxima {k : ℕ} (hk : k ∈ verifiedDegrees)
    {b : ℝ} (hl : Real.sqrt ((k:ℝ)-1) ≤ b) (hu : b ≤ Real.sqrt k) :
    IsGreatest (sortedOrders k b) (2*(k*(k-1)+1)) := by
  have hf : ∀ i ∈ verifiedDegrees, 2 ≤ i := by decide
  exact sorted_plateau (hf k hk) (verified_plateau k hk) hl hu

theorem verified_endpoints {k : ℕ} (hk : k ∈ verifiedDegrees) :
    IsGreatest (sortedOrders k (Real.sqrt k)) (2*(k*(k-1)+1)) :=
  verified_maxima hk (Real.sqrt_le_sqrt (by linarith)) le_rfl

end
end SharpMoore.General

