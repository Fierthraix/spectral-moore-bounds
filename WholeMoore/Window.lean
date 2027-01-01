module

public import Dichotomy

/-!
# A moving bound on the excess above the projective-plane order
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open SharpMoore.General MooreGeometry Finset Filter Asymptotics
open scoped Classical Topology

/-- A cutoff tending to infinity even for nonmonotone H. -/
def moving (H : ℕ → ℕ) (X : ℕ) : ℕ :=
  Nat.findGreatest (fun d => ∀ k : ℕ, X.sqrt ≤ k → 2*d^2 ≤ H k) X

theorem moving_tendsto {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) :
    Tendsto (moving H) atTop atTop := by
  apply tendsto_atTop.mpr
  intro d
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hH.eventually (eventually_ge_atTop (2*d^2)))
  filter_upwards [eventually_ge_atTop d,eventually_ge_atTop (N*N)] with X hX hY
  exact Nat.le_findGreatest hX (fun k hk => hN k ((Nat.le_sqrt.mpr hY).trans hk))

theorem moving_spec (H : ℕ → ℕ) {X k : ℕ} (h : X.sqrt ≤ k) :
    2*(moving H X)^2 ≤ H k := by
  have hf : ∀ k : ℕ, X.sqrt ≤ k → 2*(0:ℕ)^2 ≤ H k := by simp
  exact Nat.findGreatest_spec (P:=fun d => ∀ j : ℕ, X.sqrt ≤ j → 2*d^2 ≤ H j)
    (Nat.zero_le X) hf k h

theorem odd_square_mod {a : ℕ} (ho : Odd a) (hs : IsSquare a) : a%8=1 := by
  obtain ⟨r,rfl⟩ := hs
  have hr := ho.of_dvd_nat (dvd_mul_right r r)
  have ht := Nat.odd_iff.mp hr
  have h : r%8=1 ∨ r%8=3 ∨ r%8=5 ∨ r%8=7 := by omega
  rw [Nat.mul_mod]
  rcases h with h|h|h|h <;> rw [h]

/-- Excluding the top value, the maximum is within H and has the plane residue mod 16. -/
def InWindow (H : ℕ → ℕ) (k : ℕ) : Prop :=
  Restricted k ∧ ∀ n : ℕ, IsGreatest (sortedOrders k (Real.sqrt k)) n →
    n = 2*k^2 ∨ (planeSize k ≤ n ∧ n ≤ planeSize k + H k ∧ n%16 = planeSize k%16)

theorem window_of_small_squares (H : ℕ → ℕ) {X k : ℕ} (h : Restricted k)
    (hx : X.sqrt ≤ k) (hc : ∀ d : ℕ, d^2 ∣ k → d ≤ moving H X) :
    InWindow H k := by
  refine ⟨h,fun n hn => ?_⟩
  rcases h.shape hn with he|he|⟨a,_,_,ho,hs,hd,he⟩
  · exact Or.inl he
  · exact Or.inr (by rw [he]; omega)
  · have hr := odd_square_mod ho hs
    obtain ⟨d,hds⟩ := hs
    rw [← sq] at hds
    have hh := hc d (hds ▸ hd)
    have hl := Nat.pow_le_pow_left hh 2
    have hH := moving_spec H hx
    right
    refine ⟨hn.2 h.endpoint.1,?_⟩
    unfold planeSize
    omega

end
end MooreDensity

