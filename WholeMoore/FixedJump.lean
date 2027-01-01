module

public import JumpDensity

/-!
# Limiting restrictions at each fixed nontrivial class size
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open SharpMoore.General Filter Finset
open scoped Classical Topology

/-- A strict intermediate maximum of order 2(k(k−1)+a), at k=q+1. -/
def classJump (a q : ℕ) : Prop :=
  1 < a ∧ a < q ∧ IsGreatest (sortedOrders (q+1) (Real.sqrt (q+1:ℕ)))
    (2*((q+1)*q+a))

theorem classJump_forces {a q : ℕ} (hp : q.Prime) (h : Restricted (q+1))
    (he : q%4=1 → Exact (q+1)) (hj : classJump a q) :
    Odd a ∧ IsSquare a ∧ 4*a ∣ q+1 := by
  obtain ⟨ha,hq,hm⟩ := hj
  have hk := h.1
  have he₁ : planeSize (q+1) < 2*((q+1)*q+a) := by
    rw [planeSize,Nat.add_sub_cancel]
    omega
  have h3 : q%4=3 := by
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    by_contra hn
    have h₁ := he (by omega)
    exact he₁.not_ge ((h₁.2 _ (Real.sqrt_le_sqrt (by linarith)) le_rfl).2 hm.1)
  rcases h.shape hm with he₂|he₂|⟨b,_,_,ho,hs,hd,hb⟩
  · rw [sq] at he₂
    nlinarith
  · exact False.elim (he₁.ne he₂.symm)
  rw [Nat.add_sub_cancel] at hb
  have hab : a=b := by omega
  subst b
  have hc : Nat.Coprime 4 a := by
    rw [show 4=2^2 by decide]
    exact (Nat.coprime_two_left.mpr ho).pow_left 2
  exact ⟨ho,hs,hc.mul_dvd_of_dvd_of_dvd (by omega) hd⟩

theorem nonsquare_negligible {a : ℕ} (ha : ¬(Odd a ∧ IsSquare a)) :
    Tendsto (primeRatio (classJump a)) atTop (𝓝 0) := by
  have hu := transfer_upper (P:=classJump a) (Q:=fun _ => False)
    (fun _ hp h he hj => by
      obtain ⟨ho,hs,_⟩ := classJump_forces hp h he hj
      exact ha ⟨ho,hs⟩)
  have hz : primeRatio (fun _ => False) = fun _ => 0 := by funext; simp [primeRatio]
  rw [hz,limsup_const] at hu
  apply tendsto_order.mpr
  refine ⟨fun a' ha' => Eventually.of_forall (fun _ => ha'.trans_le (by unfold primeRatio; positivity)),?_⟩
  intro b hb
  exact (limsup_le_iff (primeRatio_lower _).isCoboundedUnder_le (primeRatio_upper _)).mp hu b hb

end
end MooreDensity

