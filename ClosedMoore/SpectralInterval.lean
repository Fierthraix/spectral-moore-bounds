module

public import ProjectivePlane
public import SharpBelow
public import SpectralMaximum

/-!
# Exact order on the interval just below the square-root threshold
-/

@[expose] public section
namespace ProjectiveMoore
noncomputable section
open Finset SimpleGraph Matrix MooreGap Sum AffineMoore

variable {K : Type} [Field K]

def attainable (k : ℕ) (b : ℝ) : Set ℕ := {n | ∃ (V : Type) (_ : Fintype V)
    (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    G.Connected ∧ G.IsRegularOfDegree k ∧
    SecondAtMost (G.adjMatrix ℝ) b ∧ Fintype.card V = n}

theorem projective_lower (K : Type) [Field K] [Fintype K] {b : ℝ}
    (hb : Real.sqrt (Fintype.card K) ≤ b) :
    2*((Fintype.card K)^2 + Fintype.card K + 1) ∈ attainable (Fintype.card K+1) b := by
  classical
  refine ⟨Both K,inferInstance,graph K,inferInstance,joined K,graph_regular,?_,?_⟩
  · intro v x hv hx he
    exact (graph_spectrum v x hv hx he).trans hb
  · simp [Both,Pt,Fintype.card_sum,Fintype.card_prod,sq,two_mul,add_assoc]

theorem projective_power {q : ℕ} (hp : IsPrimePow q)
    {b : ℝ} (hb : Real.sqrt q ≤ b) :
    2*(q^2+q+1) ∈ attainable (q+1) b := by
  obtain ⟨p,m,hprime,hm,rfl⟩ := (isPrimePow_nat_iff _).mp hp
  let : Fact p.Prime := ⟨hprime⟩
  let := Fintype.ofFinite (GaloisField p m)
  have he := GaloisField.card p m hm.ne'
  rw [Nat.card_eq_fintype_card] at he
  rw [← he] at hb ⊢
  exact projective_lower _ hb

/-- At every real cutoff in [√q,√(q+1)), for the indicated prime powers,
the projective plane incidence graph is optimal. -/
theorem spectral_interval {q : ℕ} (hq : 16 ≤ q) (hp : IsPrimePow q)
    {b : ℝ} (hb : Real.sqrt q ≤ b) (hu : b < Real.sqrt (q+1:ℕ)) :
    IsGreatest (attainable (q+1) b) (2*(q^2+q+1)) := by
  refine ⟨projective_power hp hb,?_⟩
  rintro n ⟨V,hv,G,he,hc,hg,hs,rfl⟩
  have := hc.nonempty
  have h := SharpMoore.below_order G (q+1) (by omega) hg hu hs
  linarith

theorem degree_seventeen :
    (∀ b : ℝ, 4 ≤ b → b < Real.sqrt 17 → IsGreatest (attainable 17 b) 546) ∧
      IsGreatest (attainable 17 (Real.sqrt 17)) 578 := by
  constructor
  · intro b hl hu
    apply spectral_interval (q := 16) (by decide)
    · exact (isPrimePow_nat_iff _).mpr ⟨2,4,by decide,by decide,rfl⟩
    · norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 16)]
    · norm_num
      exact hu
  · have hp : IsPrimePow 17 :=
      (isPrimePow_nat_iff _).mpr ⟨17,1,by decide,by decide,rfl⟩
    have he := spectral_moore_5_1 (by decide) hp
    simpa only [orders,attainable,show (2 * 17 ^ 2 : ℕ) = 578 by decide,show (↑(17:ℕ):ℝ) = 17 by norm_num] using he

end
end ProjectiveMoore
