import SharpSpacing

/-!
A stronger exclusion when the degree or its predecessor is prime.
After building the project, run lake env lean experiments/PrimeSpacing.lean.
-/
namespace SharpMoore
open SimpleGraph MooreGap

theorem prime_spacing {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hd : 17 ≤ d) (hg : G.IsRegularOfDegree d)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt d))
    (hp : d.Prime ∨ (d-1).Prime) :
    Fintype.card V = 2*d^2 ∨ Fintype.card V+2 = 2*d^2 ∨
      Fintype.card V + d ≤ 2*d^2 := by
  have hd' : d*(d-1)+d = d^2 := by
    nlinarith [congrArg (d * ·) (Nat.sub_add_cancel (by omega : 1 ≤ d))]
  by_cases hn : 2*(d*(d-1)) < Fintype.card V
  · obtain ⟨z,hz,hu,hdiv,he⟩ := order_spectrum G d hd hg hs hn
    by_cases h0 : d = z
    · exact Or.inl (by omega)
    by_cases h1 : d = z+1
    · exact Or.inr (Or.inl (by omega))
    have aux (k : ℕ) (hk : z < k) (ht : z ∣ k) : 2*z ≤ k := by
      obtain ⟨m,rfl⟩ := ht
      have hm : 2 ≤ m := by
        by_contra! e
        rcases (show m=0 ∨ m=1 by omega) with rfl|rfl <;> simp at hk
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ hm
    right
    right
    rcases hp with h|h
    · have hc := ((h.coprime_iff_not_dvd (n := z)).mpr (fun e => by have := Nat.le_of_dvd hz e; omega)).symm
      have := aux (d-1) (by omega) (hc.dvd_of_dvd_mul_left hdiv)
      omega
    · have hc := ((h.coprime_iff_not_dvd (n := z)).mpr (fun e => by have := Nat.le_of_dvd hz e; omega)).symm
      have := aux d (by omega) (hc.dvd_of_dvd_mul_right hdiv)
      omega
  · omega

#print axioms prime_spacing
end SharpMoore

namespace SharpMoore
open SimpleGraph MooreGap

/-- At degree 30, only eight orders can beat the projective construction. -/
theorem thirty_candidates {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hg : G.IsRegularOfDegree 30)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt 30))
    (hn : 1742 < Fintype.card V) :
    Fintype.card V ∈ ({1744,1746,1750,1752,1760,1770,1798,1800} : Finset ℕ) := by
  have hs' : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt (30:ℕ)) := by norm_num; exact hs
  obtain ⟨z,hz,hk,hdiv,he⟩ := order_spectrum G 30 (by decide) hg hs' (by omega)
  have hc : ∀ m : Fin 31, 1 < m.val → m.val ∣ 870 →
      2*(870+m.val) ∈ ({1744,1746,1750,1752,1760,1770,1798,1800} : Finset ℕ) := by
    decide
  rw [he]
  exact hc ⟨z,by omega⟩ (show 1 < z by omega) hdiv

#print axioms thirty_candidates
end SharpMoore

namespace SharpMoore
open SimpleGraph MooreGap

theorem divisor_gap {a p m z : ℕ} (hp : p.Prime) (hz : 0 < z)
    (hu : z < a*p) (hv : z < m) (hdiv : z ∣ a*p*m) :
    (a+1)*z ≤ a*(max (a*p) m) := by
  by_cases ht : p ∣ z
  · obtain ⟨b,rfl⟩ := ht
    have hb : b < a := by
      rw [Nat.mul_comm a p] at hu
      exact Nat.lt_of_mul_lt_mul_left hu
    have h1 : (a+1)*b ≤ a*a := by nlinarith
    calc
      _ = (a+1)*b*p := by ring
      _ ≤ a*a*p := Nat.mul_le_mul_right _ h1
      _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (le_max_left _ _)
  · have hc := (hp.coprime_iff_not_dvd.mpr ht).symm
    have hd : z ∣ a*m := hc.dvd_of_dvd_mul_left (by convert hdiv using 1; ring)
    obtain ⟨b,hb⟩ := hd
    have ha : 0 < a := Nat.pos_of_ne_zero (by intro he; simp [he] at hu)
    have hzz : z*a < z*b := by
      rw [Nat.mul_comm z a,← hb]
      exact Nat.mul_lt_mul_of_pos_left hv ha
    have hg : a < b := Nat.lt_of_mul_lt_mul_left hzz
    calc
      _ ≤ b*z := Nat.mul_le_mul_right z hg
      _ = a*m := by rw [hb,Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (le_max_right _ _)

#print axioms divisor_gap
theorem factor_spacing {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hd : 17 ≤ d) (hg : G.IsRegularOfDegree d)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt d))
    {a p : ℕ} (hp : p.Prime) (hf : d = a*p ∨ d-1 = a*p) :
    Fintype.card V = 2*d^2 ∨ Fintype.card V+2 = 2*d^2 ∨
      (a+1)*Fintype.card V + 2*d ≤ (a+1)*(2*d^2) := by
  have hd' : d*(d-1)+d = d^2 := by
    nlinarith [congrArg (d * ·) (Nat.sub_add_cancel (by omega : 1 ≤ d))]
  by_cases hn : 2*(d*(d-1)) < Fintype.card V
  · obtain ⟨z,hz,hu,hdiv,he⟩ := order_spectrum G d hd hg hs hn
    by_cases h0 : d = z
    · exact Or.inl (by omega)
    by_cases h1 : d = z+1
    · exact Or.inr (Or.inl (by omega))
    have hx : (a+1)*z ≤ a*d := by
      rcases hf with f|f
      · have hh := divisor_gap (m := d-1) (z := z) (a := a) hp hz
          (by omega) (by omega) (by rw [← f]; exact hdiv)
        rwa [← f,max_eq_left (by omega)] at hh
      · have hh := divisor_gap (m := d) (z := z) (a := a) hp hz
          (by omega) (by omega) (by rw [← f,mul_comm]; exact hdiv)
        rwa [← f,max_eq_right (by omega)] at hh
    right
    right
    rw [he,← hd']
    linarith
  · right
    right
    rw [← hd']
    nlinarith [Nat.mul_le_mul_left (a+1) (le_of_not_gt hn)]
#print axioms factor_spacing

end SharpMoore
