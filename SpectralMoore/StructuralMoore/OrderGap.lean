module

public import OddRange
public import Maxima
/-!
# Order gap for all odd exponents, and an arithmetic sufficient condition
-/

@[expose] public section
namespace MooreArithmetic
noncomputable section
open Matrix SharpMoore SharpMoore.General


open SimpleGraph MooreGap ProjectiveMoore

variable {V : Type} [Fintype V] [Nonempty V] {k r : ℕ}

theorem odd_alternatives (hr : 5 ≤ r) (ho : Odd r) (hk : k=2^r+1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hg : G.IsRegularOfDegree k)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt k))
    (hn : 2*(k*(k-1)+1) < Fintype.card V) :
    ∃ a, 3 < a ∧ a < k ∧ a ∣ k ∧ Odd a ∧ (k*(k-1)/a+1)%4 = 1 ∧
      Fintype.card V = 2*(k*(k-1)+a) ∧ Strong k a (k*(k-1)/a+1) := by
  obtain ⟨a,ha,hu,hd,hv,E⟩ := strong_large G (two_power_info hr hk).1 hg hs hn
  obtain ⟨h3,hk',hd',hao,hb⟩ := proper_classes hr ho hk ha hu hd E
  exact ⟨a,h3,hk',hd',hao,hb,hv,E⟩

theorem odd_order_bound (hr : 5 ≤ r) (ho : Odd r) (hk : k=2^r+1)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hg : G.IsRegularOfDegree k)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt k)) :
    Fintype.card V ≤ 2*(k*(k-1)+k/3) := by
  obtain ⟨hk17,hk4⟩ := two_power_info hr hk
  by_contra! hn
  obtain ⟨a,h3,hlt,⟨c,hc⟩,_,-,hV,_⟩ := odd_alternatives hr ho hk G hg hs (by omega)
  have hc3 : 3 ≤ c := by
    by_contra! h
    interval_cases c <;> omega
  have h₁ : a*3 ≤ k := hc.symm ▸ Nat.mul_le_mul_left a hc3
  omega

def NoLarger (k : ℕ) := ∀ a, 1 < a → a ≤ k → a ∣ k*(k-1) → Strong k a (k*(k-1)/a+1) → False

theorem conclude (hk : 17 ≤ k) (hp : IsPrimePow (k-1)) (he : NoLarger k) : Plateau k := by
  intro b hl hu
  constructor
  · have ht : k-1+1=k := by omega
    have hh := projective_power hp (b:=b) (by rw [Nat.cast_sub (by omega),Nat.cast_one];exact hl)
    rw [ht,show (k-1)^2+(k-1)+1=k*(k-1)+1 by nlinarith [congrArg (· * (k-1)) ht]] at hh
    exact hh
  · rintro n ⟨W,fw,G,dg,hc,hg,hs,rfl⟩
    have := hc.nonempty
    by_contra! hn
    obtain ⟨a,ha,hu',hd,_,E⟩ := strong_large G hk hg
      (fun v t hv hz ev => (hs v t hv hz ev).trans hu) hn
    exact he a ha hu' hd E

end
end MooreArithmetic

