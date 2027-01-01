module

public import PlaneDeletion
public import PrimeShape

/-!
# Top-order equivalences and the shape of the maximum away from the top
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open SharpMoore SharpMoore.General ProjectiveMoore MooreGeometry
open scoped Classical

variable {k n : ℕ}

def planeSize (k : ℕ) := 2*(k*(k-1)+1)

theorem sorted_top (hk : 17 ≤ k) :
    IsGreatest (sortedOrders k (Real.sqrt k)) (2*k^2) ↔ AffineBlocks k := by
  rw [sorted_eq (by omega), maximum_iff_penultimate hk, penultimate_iff hk]

theorem sorted_penultimate (hk : 17 ≤ k) :
    2*(k^2-1) ∈ sortedOrders k (Real.sqrt k) ↔ AffineBlocks k := by
  rw [sorted_eq (by omega),penultimate_iff hk]

theorem sorted_never (hk : 17 ≤ k) :
    ¬ IsGreatest (sortedOrders k (Real.sqrt k)) (2*(k^2-1)) := by
  rw [sorted_eq (by omega)]
  exact never_penultimate hk

theorem plane_lt_top (hk : 17 ≤ k) : planeSize k < 2*k^2 := by
  unfold planeSize
  have h : k*(k-1)+k=k^2 := by rw [← mul_add_one,Nat.sub_add_cancel (by omega),sq]
  omega

theorem Restricted.below (h : Restricted k) {b : ℝ}
    (hl : Real.sqrt ((k:ℝ)-1) ≤ b) (hu : b < Real.sqrt k) :
    IsGreatest (sortedOrders k b) (planeSize k) := by
  have hk := h.1
  refine ⟨(h.2 b hl hu.le).1,?_⟩
  rw [sorted_eq (by omega)]
  rintro n ⟨V,hv,G,hg,hc,hr,hs,rfl⟩
  have := hc.nonempty
  have hb := below_order G k hk hr hu hs
  have he : k*(k-1)+k=k^2 := by rw [← mul_add_one,Nat.sub_add_cancel (by omega),sq]
  unfold planeSize
  omega

theorem Restricted.endpoint (h : Restricted k) :
    planeSize k ∈ sortedOrders k (Real.sqrt k) ∧
      ∀ n ∈ sortedOrders k (Real.sqrt k), planeSize k < n → allowed k n :=
  h.2 _ (Real.sqrt_le_sqrt (by linarith)) le_rfl

theorem Restricted.maximum (h : Restricted k) :
    ∃ n, IsGreatest (sortedOrders k (Real.sqrt k)) n := by
  have hb : ∀ n ∈ sortedOrders k (Real.sqrt k), n ≤ 2*k^2 := by
    intro n hn
    have hk := h.1
    have he : k*(k-1)+k=k^2 := by rw [← mul_add_one,Nat.sub_add_cancel (by omega),sq]
    rcases le_or_gt n (planeSize k) with hl|hl
    · exact hl.trans (plane_lt_top hk).le
    rcases h.endpoint.2 _ hn hl with rfl|rfl|⟨a,_,ha,_,_,_,rfl⟩ <;> omega
  exact ⟨_, Nat.sSup_mem (show (sortedOrders k (Real.sqrt k)).Nonempty from ⟨_,h.endpoint.1⟩)
    ⟨_,hb⟩, fun _ hn => le_csSup ⟨_,hb⟩ hn⟩

theorem Restricted.shape (h : Restricted k)
    (hn : IsGreatest (sortedOrders k (Real.sqrt k)) n) :
    n = 2*k^2 ∨ n = planeSize k ∨
    ∃ a : ℕ, 1 < a ∧ a < k-1 ∧ Odd a ∧ IsSquare a ∧ a ∣ k ∧ n = 2*(k*(k-1)+a) := by
  rcases (hn.2 h.endpoint.1).eq_or_lt with he|he
  · exact Or.inr (Or.inl he.symm)
  rcases h.endpoint.2 n hn.1 he with ha|ha|ha
  · exact Or.inl ha
  · exact False.elim (sorted_never h.1 (ha ▸ hn))
  · exact Or.inr (Or.inr ha)

end
end MooreDensity

