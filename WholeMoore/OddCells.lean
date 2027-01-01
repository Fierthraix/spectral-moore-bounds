module

public import OddException
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring

/-!
# Exact forbidden residue counts for an odd exceptional class size

At an odd prime p, use three constraints on the reduction modulo p
together with their exact-valuation refinements modulo p². The constraint
on 2z−1 omits x=1 modulo p to avoid the primality obstruction.
-/

@[expose] public section
namespace MooreDensity
open Finset
noncomputable section
open scoped Classical

namespace OddCells
variable (p : ℕ) [Fact p.Prime]

def lower : ZMod (p^2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) _

def fibre (u : ZMod p) : Finset (ZMod (p^2)) := {a | lower p a = u}

def liftSet (S : Finset (ZMod p)) : Finset (ZMod (p^2)) := {a | lower p a ∈ S}

private theorem fibre_card (u : ZMod p) : (fibre p u).card = p := by
  have sur : Function.Surjective (lower p) := ZMod.castHom_surjective _
  have eq (v : ZMod p) : (fibre p v).card = (fibre p u).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range (lower p) (sur v) (sur u)
  have he := sum_card_fiberwise_eq_card_filter univ univ (lower p)
  change (∑ i : ZMod p, (fibre p i).card) = _ at he
  simp only [eq,sum_const,card_univ,ZMod.card,smul_eq_mul,mem_univ,filter_true] at he
  exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (by rw [he,pow_two])

private theorem lift_card (S : Finset (ZMod p)) : (liftSet p S).card = S.card*p := by
  have he := sum_card_fiberwise_eq_card_filter univ S (lower p)
  change (∑ i ∈ S, (fibre p i).card) = (liftSet p S).card at he
  simpa only [fibre_card,sum_const,smul_eq_mul] using he.symm

def bad (c : ZMod p) : Finset (ZMod p) := {u | ¬IsSquare (c*u)}

private theorem bad_card (hp2 : p ≠ 2) (c : ZMod p) (hc : c ≠ 0) :
    (bad p c).card = (p-1)/2 := by
  let χ := quadraticChar (ZMod p)
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ringChar.eq (ZMod p) p]
    exact hp2
  have hzero : ∑ u : ZMod p, χ (c*u) = 0 :=
    (Equiv.sum_comp (Equiv.mulLeft₀ c hc) χ).trans (quadraticChar_sum_zero hchar)
  have ht (u : ZMod p) : 2*(if ¬IsSquare (c*u) then (1:ℤ) else 0) =
      1 - χ (c*u) - (if u=0 then 1 else 0) := by
    by_cases hu : u=0
    · simp [hu,χ,IsSquare.zero]
    have hcu := mul_ne_zero hc hu
    by_cases hs : IsSquare (c*u)
    · rw [ite_eq_right (not_not.mpr hs),ite_eq_right hu,show χ (c*u) = 1 from
        (quadraticChar_one_iff_isSquare hcu).mpr hs]
      decide
    · rw [ite_eq_left hs,ite_eq_right hu,show χ (c*u) = -1 from
        quadraticChar_neg_one_iff_not_isSquare.mpr hs]
      decide
  have he := Finset.sum_congr (s₁ := (univ : Finset (ZMod p))) rfl (fun i _ => ht i)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib,hzero,
    Finset.sum_boole] at he
  have h₁ : (2:ℤ)*(bad p c).card = p-1 := by
    simpa [bad,ZMod.card] using he
  omega

def half : ZMod (p^2) := (((p^2+1)/2 : ℕ) : ZMod (p^2))

private theorem twice_half (hp2 : p ≠ 2) : 2*half p = 1 := by
  have h := Nat.odd_iff.mp (((Fact.out : p.Prime).odd_of_ne_two hp2).pow (n:=2))
  have he : 2*((p^2+1)/2) = p^2+1 := by omega
  have hc := congrArg (fun a : ℕ => (a : ZMod (p^2))) he
  simpa only [half,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
    ZMod.natCast_self,zero_add] using hc

private theorem twice_lower_half (hp2 : p ≠ 2) : 2*lower p (half p) = 1 := by
  have h := congrArg (lower p) (twice_half p hp2)
  simpa only [map_mul,map_ofNat,map_one] using h

private theorem two_ne_zero (hp2 : p ≠ 2) : (2:ZMod p) ≠ 0 :=
  left_ne_zero_of_mul (by rw [twice_lower_half p hp2]; exact one_ne_zero)

def axisLeft (s : ZMod p) :=
  ((fibre p 0).erase 0) ×ˢ liftSet p (bad p (s*2))

def axisRight (s : ZMod p) :=
  (liftSet p (bad p (-s))) ×ˢ (fibre p 0).erase 0

def hyperbola :=
  (univ.erase (0:ZMod p)).biUnion fun u => (fibre p u) ×ˢ (fibre p (2*u)⁻¹)

def special :=
  liftSet p ((bad p (-1)).erase 1) ×ˢ
    (fibre p (lower p (half p))).erase (half p)

end OddCells
open OddCells
variable (p : ℕ) [Fact p.Prime]

/-- Four mutually disjoint local obstructions modulo p². -/
def oddCells (s : ZMod p) : Finset (ZMod (p^2) × ZMod (p^2)) :=
  axisLeft p s ∪ axisRight p s ∪ hyperbola p ∪ special p

private theorem hyperbola_card : (hyperbola p).card = (p-1)*p^2 := by
  unfold hyperbola
  rw [card_biUnion]
  · simp [card_product,fibre_card,ZMod.card,card_erase_of_mem,pow_two]
  intro u _ v _ huv
  refine Finset.disjoint_left.mpr ?_
  intro w hw hw'
  have e₁ : lower p w.1 = u := (mem_filter.mp (mem_product.mp hw).1).2
  have e₂ : lower p w.1 = v := (mem_filter.mp (mem_product.mp hw').1).2
  exact huv (e₁.symm.trans e₂)

private theorem special_card (hp2 : p ≠ 2) :
    (special p).card = ((p-1)/2 - (if p%4=3 then 1 else 0))*p*(p-1) := by
  have hh : half p ∈ fibre p (lower p (half p)) := by simp [fibre]
  have ht : 1 ∈ bad p (-1) ↔ p%4=3 := by
    simp [bad,ZMod.exists_sq_eq_neg_one_iff]
  rw [special,card_product,lift_card,card_erase_of_mem hh,fibre_card]
  split
  next h => rw [card_erase_of_mem (ht.mpr h),bad_card p hp2 _ (by simp)]
  next h => rw [erase_eq_of_notMem (mt ht.mp h),bad_card p hp2 _ (by simp),Nat.sub_zero]

variable {p} {w : ZMod (p^2) × ZMod (p^2)} {s : ZMod p}

private theorem left_spec (h : w ∈ axisLeft p s) :
    lower p w.1 = 0 ∧ w.1 ≠ 0 ∧ ¬IsSquare (s*2*lower p w.2) := by
  simp only [axisLeft,fibre,bad,liftSet,mem_product,mem_erase,mem_filter,mem_univ,
    true_and] at h
  exact ⟨h.1.2,h.1.1,h.2⟩

private theorem right_spec (h : w ∈ axisRight p s) :
    lower p w.2 = 0 ∧ w.2 ≠ 0 ∧ ¬IsSquare (-s*lower p w.1) := by
  simp only [axisRight,fibre,bad,liftSet,mem_product,mem_erase,mem_filter,mem_univ,
    true_and] at h
  exact ⟨h.2.2,h.2.1,h.1⟩

private theorem hyperbola_spec (hp2 : p ≠ 2) (h : w ∈ hyperbola p) :
    2 * lower p w.1 * lower p w.2 = 1 := by
  obtain ⟨u,hu,hw⟩ := mem_biUnion.mp h
  have h1 := (mem_filter.mp (mem_product.mp hw).1).2
  have h2 := (mem_filter.mp (mem_product.mp hw).2).2
  rw [h1,h2]
  exact mul_inv_cancel₀ (mul_ne_zero (two_ne_zero p hp2) (mem_erase.mp hu).1)

private theorem special_spec (hp2 : p ≠ 2) (h : w ∈ special p) :
    lower p w.1 ≠ 1 ∧ ¬IsSquare (-(lower p w.1)) ∧
    2*lower p w.2 = 1 ∧ 2*w.2 ≠ 1 := by
  simp only [special,fibre,bad,liftSet,mem_product,mem_erase,mem_filter,mem_univ,
    true_and,neg_one_mul] at h
  refine ⟨h.1.1,h.1.2,by rw [h.2.2,twice_lower_half p hp2],fun he => h.2.1 ?_⟩
  calc
    _ = (2*half p)*w.2 := by rw [twice_half p hp2,one_mul]
    _ = half p*(2*w.2) := by ring
    _ = half p := by rw [he,mul_one]

private theorem left_ne_zero (h : w ∈ axisLeft p s) : lower p w.2 ≠ 0 := by
  intro he
  exact (left_spec h).2.2 (by rw [he,mul_zero]; exact IsSquare.zero)

private theorem right_ne_zero (h : w ∈ axisRight p s) : lower p w.1 ≠ 0 := by
  intro he
  exact (right_spec h).2.2 (by rw [he,mul_zero]; exact IsSquare.zero)

/-- The overlap correction is one precisely when −1 is nonsquare. -/
theorem oddCells_card (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (s : ZMod p) (hs : s ≠ 0) :
    (oddCells p s).card = p*(p-1)*(2*p-1+((p-1)/2 - (if p%4=3 then 1 else 0))) := by
  have hLR : Disjoint (axisLeft p s) (axisRight p s) :=
    disjoint_left.mpr fun _ hl hr => left_ne_zero hl (right_spec hr).1
  have hLH : Disjoint (axisLeft p s ∪ axisRight p s) (hyperbola p) := by
    apply disjoint_left.mpr
    intro w hw hh
    have he := hyperbola_spec hp2 hh
    rcases mem_union.mp hw with hl|hr
    · simp [(left_spec hl).1] at he
    · simp [(right_spec hr).1] at he
  have hLS : Disjoint (axisLeft p s ∪ axisRight p s ∪ hyperbola p) (special p) := by
    apply disjoint_left.mpr
    intro w hw hsp
    obtain ⟨hne,hns,h2,-⟩ := special_spec hp2 hsp
    rw [mem_union,mem_union] at hw
    rcases hw with (hl|hr)|hh
    · exact hns (by rw [(left_spec hl).1,neg_zero]; exact IsSquare.zero)
    · simp [(right_spec hr).1] at h2
    · have he := hyperbola_spec hp2 hh
      rw [mul_comm 2,mul_assoc,h2,mul_one] at he
      exact hne he
  have ho := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp2)
  have hz : 0 ∈ fibre p 0 := by simp [fibre]
  rw [oddCells,card_union_of_disjoint hLS,card_union_of_disjoint hLH,
    card_union_of_disjoint hLR,special_card p hp2,hyperbola_card,axisLeft,axisRight,
    card_product,card_product,card_erase_of_mem hz,fibre_card,lift_card,lift_card,
    bad_card p hp2 _ (mul_ne_zero hs (two_ne_zero p hp2)),bad_card p hp2 _ (neg_ne_zero.mpr hs)]
  have eq : (p-1)*((p-1)/2*p) + ((p-1)/2*p)*(p-1) = p*(p-1)*(p-1) := by
    calc
      _ = p*(p-1)*(2*((p-1)/2)) := by ring
      _ = _ := by rw [show 2*((p-1)/2)=p-1 by omega]
  rw [eq,show 2*p-1=p+(p-1) by omega]
  ring

private theorem exact_factor {n : ℕ} (h₁ : (n:ZMod p)=0) (h₂ : (n:ZMod (p^2))≠0) :
    p ∣ n ∧ ¬p ∣ n/p := by
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp h₁
  exact ⟨hd,fun h => h₂ ((ZMod.natCast_eq_zero_iff _ _).mpr
    (by rw [pow_two]; exact (Nat.dvd_div_iff_mul_dvd hd).mp h))⟩

/-- An actual candidate avoids all four forbidden cells at each smaller odd prime. -/
theorem OddLocal.avoid {x z : ℕ} (H : OddLocal x z) (hz : 0<z) (hq : (2*x*z-1).Prime)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hlt : p < 2*x*z-1) :
    ((x:ZMod (p^2)),(z:ZMod (p^2))) ∉
      oddCells p (if x%4=3 then 1 else -1) := by
  intro hw
  rw [oddCells,mem_union,mem_union,mem_union] at hw
  rcases hw with ((hl|hr)|hh)|hsp
  · have hl' := left_spec hl
    have hn := left_ne_zero hl
    simp only [map_natCast] at hl' hn
    obtain ⟨hd,hv⟩ := exact_factor hl'.1 hl'.2.1
    exact hl'.2.2 (H.left p hd hv (by rwa [← ZMod.natCast_eq_zero_iff]))
  · have hr' := right_spec hr
    have hn := right_ne_zero hr
    simp only [map_natCast] at hr' hn
    obtain ⟨hd,hv⟩ := exact_factor hr'.1 hr'.2.1
    exact hr'.2.2 (H.right p hd hv (by rwa [← ZMod.natCast_eq_zero_iff]))
  · have he := hyperbola_spec hp2 hh
    simp only [map_natCast] at he
    have hd : p ∣ 2*x*z-1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_mul,
        Nat.cast_mul,Nat.cast_ofNat,he,sub_self]
    exact (hlt.ne (((Nat.dvd_prime hq).mp hd).resolve_left (Fact.out : p.Prime).ne_one))
  · have he := special_spec hp2 hsp
    simp only [map_natCast] at he
    have hn : ¬p ∣ x := by
      intro hd
      exact he.2.1 (by rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,neg_zero]; exact IsSquare.zero)
    have h1 : ((2*z-1:ℕ):ZMod p)=0 := by
      rw [Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,he.2.2.1,sub_self]
    have h2 : ((2*z-1:ℕ):ZMod (p^2))≠0 := by
      rw [Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,ne_eq,sub_eq_zero]
      exact he.2.2.2
    obtain ⟨hd,hv⟩ := exact_factor h1 h2
    exact he.2.1 (H.quot p hd hv hn)

end
end MooreDensity
