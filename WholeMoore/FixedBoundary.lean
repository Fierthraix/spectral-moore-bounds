module

public import BoundaryVariance
public import GraphReduction
public import OddException
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Fixed divisor boundaries for the spectral Moore problem

For fixed odd x>1 use p ≡ −1 modulo 4x. Then −x is a nonsquare.
For fixed odd z use p ≡ 4z+1 modulo 8z. Both signs of 2z are
nonsquares. Thus each boundary has a fixed shifted-divisibility
test along a full prime progression.
-/

@[expose] public section
noncomputable section
namespace MooreDensity
open Finset Filter Asymptotics Boundary

private theorem square_neg_progression {x p : ℕ} [Fact p.Prime] (hx : Odd x)
    (hc : p ≡ 4*x-1 [MOD 4*x]) : ¬IsSquare (-(x:ZMod p)) := by
  have hp : p%4=3 := by
    have h := hc.of_dvd (dvd_mul_right 4 x)
    have := hx.pos
    unfold Nat.ModEq at h
    omega
  have hp' : Odd p := Nat.odd_iff.mpr (by omega)
  have hx' := Nat.odd_iff.mp hx
  have hpx : jacobiSym p x = jacobiSym (-1) x := by
    apply jacobiSym.mod_left'
    have h := (hc.add_right 1).of_dvd (dvd_mul_left x 4)
    rw [Nat.sub_add_cancel (by have := hx.pos; omega)] at h
    have hd : x ∣ p+1 := Nat.modEq_zero_iff_dvd.mp
      (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)))
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    rw [sub_neg_eq_add]
    exact_mod_cast hd
  have h1 : jacobiSym x p = 1 := by
    rcases (show x%4=1 ∨ x%4=3 by omega) with h|h
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four h hp', hpx,
        jacobiSym.at_neg_one hx, ZMod.χ₄_nat_eq_if_mod_four,hx',h]
      decide
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four h hp, hpx,
        jacobiSym.at_neg_one hx, ZMod.χ₄_nat_eq_if_mod_four,hx',h]
      decide
  have hn : jacobiSym (-(x:ℤ)) p = -1 := by
    rw [jacobiSym.neg _ hp',h1,ZMod.χ₄_nat_eq_if_mod_four,Nat.odd_iff.mp hp',hp]
    decide
  simpa only [Int.cast_neg,Int.cast_natCast] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hn

private theorem square_pos_progression {z p : ℕ} [Fact p.Prime] (hz : Odd z)
    (hc : p ≡ 4*z+1 [MOD 8*z]) (hlt : z < p) (x : ℕ) :
    ¬IsSquare ((if x%4=3 then (1:ZMod p) else -1) * 2 * z) := by
  have hp : p%8=5 := by
    have h := hc.of_dvd (dvd_mul_right 8 z)
    have := Nat.odd_iff.mp hz
    unfold Nat.ModEq at h
    omega
  have h1 : jacobiSym z p = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hz (show p%4=1 by omega)]
    have h : p ≡ 1 [MOD z] := by
      apply (hc.of_dvd (dvd_mul_left z 8)).trans
      simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left z 4)).add_right 1
    have h' : (p:ℤ) ≡ 1 [ZMOD (z:ℤ)] := by exact_mod_cast Int.natCast_modEq_iff.mpr h
    rw [jacobiSym.mod_left' h', jacobiSym.one_left]
  have hz' : (z:ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hz.pos hlt
  have hs : IsSquare (z:ZMod p) := by
    simpa only [Int.cast_natCast] using ZMod.isSquare_of_jacobiSym_eq_one h1
  intro h
  have hh := IsSquare.of_mul_right hz' h hs
  split at hh
  · rw [one_mul] at hh
    have := (ZMod.exists_sq_eq_two_iff (by omega : p≠2)).mp hh
    omega
  · rw [neg_one_mul] at hh
    have := (ZMod.exists_sq_eq_neg_two_iff (by omega : p≠2)).mp hh
    omega

private theorem exact_first {p b c : ℕ} (hp : p.Prime) (hb : ¬p ∣ b)
    (he : p ∣ b*c ∧ ¬p^2 ∣ b*c) : p ∣ c ∧ ¬p ∣ c/p := by
  have hd := (hp.dvd_mul.mp he.1).resolve_left hb
  refine ⟨hd, fun h => he.2 ?_⟩
  rw [sq]
  exact dvd_mul_of_dvd_right ((Nat.dvd_div_iff_mul_dvd hd).mp h) _

private theorem plus_one {m : ℕ} (hm : 1 ≤ m) :
    (↑(2*m-1:ℕ) - (-1:ℤ)).natAbs = 2*m := by
  have h : ↑(2*m-1:ℕ) - (-1:ℤ) = ↑(2*m:ℕ) := by omega
  rw [h,Int.natAbs_natCast]

theorem edge_sparse : Sparse fun m => ¬edgeFree m := by
  apply sparse_of_ap (a:=-1) (by decide) (by decide : Nat.Coprime 3 4) 2
  intro m hm h p hp hc hlt he
  rw [plus_one hm] at he
  obtain ⟨hd,hv⟩ := exact_first hp (Nat.not_dvd_of_pos_of_lt (by decide) hlt) he
  exact h ⟨p,hp,hc,hd,hv⟩

private theorem small_x (x : ℕ) :
    Sparse fun m => ∃ z, m=x*z ∧ 1<x ∧ Odd x ∧ Odd z ∧ OddLocal x z := by
  by_cases hx : 1 < x
  · let _ : NeZero (4*x) := ⟨by omega⟩
    have hcop : (4*x-1).Coprime (4*x) := (Nat.coprime_self_sub_left (by omega)).mpr (by simp)
    apply sparse_of_ap (a:=(x:ℤ)-1) (by omega) hcop x
    rintro m _ ⟨z,rfl,-,hxo,hzo,h⟩ p hp hc hlt he
    let _ : Fact p.Prime := ⟨hp⟩
    have hz := hzo.pos
    have heq : ↑(2*(x*z)-1:ℕ) - ((x:ℤ)-1) = ↑(x*(2*z-1):ℕ) := by
      rw [Nat.mul_sub x, mul_one, mul_left_comm x 2 z]
      have hzx := Nat.le_mul_of_pos_right x hz
      omega
    rw [heq,Int.natAbs_natCast] at he
    have hn := Nat.not_dvd_of_pos_of_lt hx.pos hlt
    obtain ⟨hd,hv⟩ := exact_first hp hn he
    exact square_neg_progression hxo hc (h.quot p hd hv hn)
  · apply edge_sparse.mono
    rintro _ ⟨_,-,h,-⟩
    exact (hx h).elim

private theorem small_z (z : ℕ) :
    Sparse fun m => ∃ x, m=x*z ∧ 1<x ∧ Odd x ∧ Odd z ∧ OddLocal x z := by
  by_cases hz : 0 < z
  · let _ : NeZero (8*z) := ⟨by omega⟩
    have h2 : (4*z+1).Coprime 2 := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega)))
    have h4 : (4*z+1).Coprime (4*z) := Nat.coprime_self_add_left.mpr (by simp)
    have hcop : (4*z+1).Coprime (8*z) := by
      rw [show 8*z=2*(4*z) by ring]
      exact h2.mul_right h4
    apply sparse_of_ap (a:=-1) (by decide) hcop (2*z)
    rintro m hm ⟨x,rfl,-,-,hzo,h⟩ p hp hc hlt he
    let _ : Fact p.Prime := ⟨hp⟩
    rw [plus_one hm,show 2*(x*z)=2*z*x by ring] at he
    obtain ⟨hd,hv⟩ := exact_first hp (Nat.not_dvd_of_pos_of_lt (by omega) hlt) he
    have hn := Nat.not_dvd_of_pos_of_lt hz (show z<p by omega)
    exact square_pos_progression hzo hc (by omega) x (h.left p hd hv hn)
  · apply edge_sparse.mono
    rintro _ ⟨_,-,-,-,h,-⟩
    exact (hz h.pos).elim

/-- The edge obstruction and both small-divisor boundaries. -/
def fixedBoundary (T X : ℕ) : Finset ℕ :=
  selected (fun m => ¬edgeFree m ∨ ∃ x z, m=x*z ∧ 1<x ∧ Odd x ∧ Odd z ∧
    OddLocal x z ∧ (x<T ∨ z<T)) X

theorem mem_fixedBoundary {m T X : ℕ} :
    m ∈ fixedBoundary T X ↔ 1 ≤ m ∧ m ≤ X ∧ (2*m-1).Prime ∧
      (¬edgeFree m ∨ ∃ x z, m=x*z ∧ 1<x ∧ Odd x ∧ Odd z ∧ OddLocal x z ∧ (x<T ∨ z<T)) := by
  rw [fixedBoundary,mem_selected,mem_Icc,and_assoc]

/-- Fixed small divisors and failed edge exclusions give zero density
on the prime scale. No uniformity in T is assumed or required. -/
theorem fixed_little (T : ℕ) :
    (fun X : ℕ => ((fixedBoundary T X).card : ℝ)) =o[atTop]
    (fun X : ℕ => (X:ℝ) / Real.log X) := by
  have h := edge_sparse.or ((sparse_exists_lt small_x T).or (sparse_exists_lt small_z T))
  apply h.mono (P:=fun m => ¬edgeFree m ∨ ∃ x z, m=x*z ∧ 1<x ∧ Odd x ∧ Odd z ∧
    OddLocal x z ∧ (x<T ∨ z<T))
  rintro m (hm | ⟨x,z,he,hx,hxo,hzo,hl,ht|ht⟩)
  · exact Or.inl hm
  · exact Or.inr (Or.inl ⟨x,ht,z,he,hx,hxo,hzo,hl⟩)
  · exact Or.inr (Or.inr ⟨z,ht,x,he,hx,hxo,hzo,hl⟩)

end MooreDensity
end
