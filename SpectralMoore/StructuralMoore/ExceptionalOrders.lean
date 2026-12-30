module

public import SignedGraph
public import SignedNullity
/-!
# How many different orders above the projective plane are possible?
-/

@[expose] public section
namespace MooreArithmetic
noncomputable section
open Matrix SharpMoore SharpMoore.General


open SimpleGraph MooreGap ProjectiveMoore

variable {k r : ℕ}

/-- No certificate is assumed. Here d is the nullity of a concrete binary matrix.
The same set S works at every real threshold at or below the upper endpoint. -/
theorem exceptional_orders (hr : 5 ≤ r) (ho : Odd r) (hk : k=2^r+1) (hs : Squarefree k) :
    ∃ S : Finset ℕ, S.card ≤ 2 ^ signedNullity k - 1 ∧
      ∀ b : ℝ, b ≤ Real.sqrt k → ∀ n ∈ sortedOrders k b, 2*(k*(k-1)+1) < n → n ∈ S := by
  obtain ⟨U,hU⟩ := exists_nullity_certificate k
  refine ⟨(candidateClasses U).image (fun a => 2*(k*(k-1)+a)),
    Finset.card_image_le.trans (Finset.card_image_le.trans (signedCandidates_card U)),?_⟩
  intro b hb n hn hl
  have hk17 := (two_power_info hr hk).1
  rw [sorted_eq (by omega : 2 ≤ k)] at hn
  obtain ⟨W,fw,G,dg,hc,hg,hg',rfl⟩ := hn
  have := hc.nonempty
  obtain ⟨a,ha,hu,hd,hv,E⟩ := strong_large G hk17 hg
    (fun v t hv hz ev => (hg' v t hv hz ev).trans hb) hl
  exact Finset.mem_image.mpr ⟨a,class_mem hr ho hk hs hU ha hu hd E,hv.symm⟩

/-- Two graphs beating the plane at nullity one must have the same order. -/
theorem same_exceptional_order (hr : 5 ≤ r) (ho : Odd r) (hk : k=2^r+1) (hs : Squarefree k)
    (hn : signedNullity k = 1) {b b' : ℝ} (hb : b ≤ Real.sqrt k) (hb' : b' ≤ Real.sqrt k)
    {m n : ℕ} (hm : m ∈ sortedOrders k b) (hn' : n ∈ sortedOrders k b')
    (hm₀ : 2*(k*(k-1)+1) < m) (hn₀ : 2*(k*(k-1)+1) < n) : m = n := by
  obtain ⟨S,hS,hmem⟩ := exceptional_orders hr ho hk hs
  rw [hn] at hS
  exact Finset.card_le_one.mp hS m (hmem b hb m hm hm₀) n (hmem b' hb' n hn' hn₀)

end
end MooreArithmetic

