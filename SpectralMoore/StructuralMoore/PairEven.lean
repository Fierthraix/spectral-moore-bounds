module

public import Paired

/-!
# Even proper class sizes for degree 2pr

The quotient determinant forces k-a to be a square in each case.
At a = 2 and 2p this contradicts its residue modulo 16. At a = 2r
the factor r occurs once in 2r(p-1).
-/

@[expose] public section
namespace SharpMoore.General

private theorem nonsquare_mod16 {n : ℕ} (hm : n%16 = 12 ∨ n%16 = 8) :
    ¬IsSquare n := by
  rintro ⟨x,rfl⟩
  rw [Nat.mul_mod] at hm
  have hs : ∀ y : Fin 16, y.val*y.val%16 ≠ 12 ∧ y.val*y.val%16 ≠ 8 := by decide
  exact (hs ⟨x%16,Nat.mod_lt _ (by decide)⟩).elim (fun h₁ h₂ => hm.elim h₁ h₂)

theorem even_exclusions {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp3 : p%8 = 3) (hr5 : r%8 = 5) (hpr : p < r) {a : ℕ}
    (ha : a=2 ∨ a=2*p ∨ a=2*r)
    (D : Tests (2*p*r) a ((2*p*r)*(2*p*r-1)/a+1)) : False := by
  have hp' := hp.two_le
  have hpr' : r < p*r := by nlinarith
  have hpr8 : p*r%8 = 7 := by rw [Nat.mul_mod,hp3,hr5]
  have hm : 2*p*r = 2*(p*r) := Nat.mul_assoc _ _ _
  have ho : Odd (2*p*r-1) := Nat.odd_iff.mpr (by omega)
  have hu : a < 2*p*r := by rcases ha with h|h|h <;> omega
  have hodd : Odd (2*p*r*(2*p*r-1)/a+1-1) := by
    rw [Nat.add_sub_cancel]
    rcases ha with rfl|rfl|rfl
    · rw [show 2*p*r*(2*p*r-1)/2 = p*r*(2*p*r-1) from
        Nat.div_eq_of_eq_mul_left (by decide) (by ring)]
      exact (Nat.odd_iff.mpr (by omega : p*r%2 = 1)).mul ho
    · rw [show 2*p*r*(2*p*r-1)/(2*p) = r*(2*p*r-1) from
        Nat.div_eq_of_eq_mul_left (by omega) (by ring)]
      exact (Nat.odd_iff.mpr (by omega : r%2 = 1)).mul ho
    · rw [show 2*p*r*(2*p*r-1)/(2*r) = p*(2*p*r-1) from
        Nat.div_eq_of_eq_mul_left (by omega) (by ring)]
      exact (Nat.odd_iff.mpr (by omega : p%2 = 1)).mul ho
  have hs := odd_quotient hu hodd D
  rcases ha with rfl|rfl|rfl
  · exact nonsquare_mod16 (Or.inl (by omega)) hs
  · exact nonsquare_mod16 (Or.inr (by omega)) hs
  · rw [show 2*p*r-2*r = r*(2*(p-1)) by
      rw [Nat.mul_sub,Nat.mul_one,Nat.mul_sub]
      ring_nf] at hs
    obtain ⟨x,hx⟩ := hs
    have hxx : r ∣ x*x := by rw [← hx]; exact dvd_mul_right _ _
    obtain ⟨z,hz⟩ := (hr.dvd_mul.mp hxx).elim id id
    have hdiv : r ∣ 2*(p-1) := by
      refine ⟨z*z,Nat.eq_of_mul_eq_mul_left hr.pos ?_⟩
      rw [hx,hz]
      ring
    have hsmall := (hr.dvd_mul.mp hdiv).resolve_left
      (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
    have := Nat.le_of_dvd (by omega : 0 < p-1) hsmall
    omega

end SharpMoore.General
