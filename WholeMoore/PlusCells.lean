module

public import PlusException
public import OddWeights
import Mathlib.Tactic.Ring

/-!
# Transport of the original residue cells to degrees divisible by four

For the first cell, translate and possibly reflect the second coordinate
to test 1−2z. For the fourth cell, negate the first coordinate to test x.
This omits x=−1 modulo p in the fourth cell. Omitting that residue is
harmless and gives the same exact density as in the twice-odd case.
-/

@[expose] public section
namespace MooreDensity
open Finset OddCells
noncomputable section
open scoped Classical

namespace PlusCells
variable (p : ℕ) [Fact p.Prime]

def transport (sg back : Bool) (w : ZMod (p^2) × ZMod (p^2)) :
    ZMod (p^2) × ZMod (p^2) :=
  if lower p w.1 = 0 then
    (w.1, if sg then half p - w.2 else if back then w.2 - half p else half p + w.2)
  else if 2*lower p w.2 = 1 ∧ lower p w.1 ≠ 1 ∧ lower p w.1 ≠ -1 then
    (-w.1,w.2)
  else w

private theorem injective (sg : Bool) : Function.Injective (transport p sg false) := by
  suffices Function.LeftInverse (transport p sg true) (transport p sg false) from this.injective
  rintro ⟨u,v⟩
  by_cases hu : lower p u = 0
  · cases sg <;> simp [transport,hu]
  by_cases h : 2*lower p v = 1 ∧ lower p u ≠ 1 ∧ lower p u ≠ -1
  · have h₁ : -lower p u ≠ 1 := fun e => h.2.2 (neg_eq_iff_eq_neg.mp e)
    have h₂ : -lower p u ≠ -1 := fun e => h.2.1 (neg_inj.mp e)
    simp only [transport,hu,ite_false,h,ite_true,map_neg,neg_eq_zero,h₁,h₂,
      ne_eq,not_false_eq_true,and_self,neg_neg]
  · simp only [transport,hu,h,ite_false]

private theorem twice_half (hp2 : p ≠ 2) : 2*half p = 1 := by
  have h := Nat.odd_iff.mp (((Fact.out : p.Prime).odd_of_ne_two hp2).pow (n:=2))
  have he : 2*((p^2+1)/2) = p^2+1 := by omega
  have hc := congrArg (fun a : ℕ => (a : ZMod (p^2))) he
  simpa only [half,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
    ZMod.natCast_self,zero_add] using hc

private theorem lower_half (hp2 : p ≠ 2) : 2*lower p (half p) = 1 := by
  have h := congrArg (lower p) (twice_half p hp2)
  simpa only [map_mul,map_ofNat,map_one] using h

private theorem exact_factor {n : ℕ} (h₁ : (n:ZMod p)=0) (h₂ : (n:ZMod (p^2))≠0) :
    p ∣ n ∧ ¬p ∣ n/p := by
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp h₁
  exact ⟨hd,fun h => h₂ ((ZMod.natCast_eq_zero_iff _ _).mpr
    (by rw [pow_two]; exact (Nat.dvd_div_iff_mul_dvd hd).mp h))⟩

end PlusCells
open PlusCells

def plusCells (p : ℕ) [Fact p.Prime] (sg : Bool) : Finset (ZMod (p^2) × ZMod (p^2)) :=
  (oddCells p (if sg then 1 else -1)).image (transport p sg false)

theorem plusCells_card (p : ℕ) [Fact p.Prime] (sg : Bool) :
    (plusCells p sg).card = (oddCells p (if sg then 1 else -1)).card :=
  card_image_of_injective _ (PlusCells.injective p sg)

theorem plusDensity_eq (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (sg : Bool) :
    oddDensity p = ((plusCells p sg).card:ℝ) / (p:ℝ)^4 := by
  rw [plusCells_card]
  exact oddDensity_eq p hp _ (by split <;> simp)


theorem PlusLocal.avoid {x z : ℕ} (H : PlusLocal x z) (hz : 0<z)
    (hq : (2*x*z-1).Prime) (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hlt : p < 2*x*z-1) :
    ((x:ZMod (p^2)),(z:ZMod (p^2))) ∉ plusCells p (decide (x%4=3)) := by
  intro hw
  obtain ⟨⟨u,v⟩,hm,he⟩ := mem_image.mp hw
  rw [oddCells,mem_union,mem_union,mem_union] at hm
  rcases hm with ((hl|hr)|hh)|hsp
  · simp only [axisLeft,fibre,bad,liftSet,mem_product,mem_erase,mem_filter,mem_univ,
      true_and,decide_eq_true_eq] at hl
    simp only [transport,hl.1.2,ite_true,decide_eq_true_eq,Bool.false_eq_true,
      ite_false,Prod.mk.injEq] at he
    have hx : (x:ZMod p) = 0 := by rw [← map_natCast (lower p), ← he.1,hl.1.2]
    have hx2 : (x:ZMod (p^2)) ≠ 0 := by rw [← he.1]; exact hl.1.1
    have hn : ¬ IsSquare (1 - 2*(z:ZMod p)) := by
      rw [← map_natCast (lower p), ← he.2]
      apply mt _ hl.2
      split <;> simp only [map_sub,map_add,mul_sub,mul_add,lower_half p hp2]
      · simp
      · simp
    have hnd : ¬p ∣ 2*z-1 := by
      intro hd
      have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at h
      exact hn (by rw [h,sub_self]; exact IsSquare.zero)
    obtain ⟨hd,hv⟩ := exact_factor p hx hx2
    exact hn (H.left p hd hv hnd)
  · simp only [axisRight,fibre,bad,liftSet,mem_product,mem_erase,mem_filter,mem_univ,
      true_and,decide_eq_true_eq] at hr
    have hu : lower p u ≠ 0 := fun h => hr.1 (by rw [h,mul_zero]; exact IsSquare.zero)
    simp [transport,hu,hr.2.2] at he
    obtain ⟨eu,ev⟩ := he
    subst u v
    simp only [map_natCast] at hr
    have hnd : ¬p ∣ x := by rw [← ZMod.natCast_eq_zero_iff]; simpa only [map_natCast] using hu
    obtain ⟨hd,hv⟩ := exact_factor p hr.2.2 hr.2.1
    exact hr.1 (H.right p hd hv hnd)
  · obtain ⟨r,hr,hw⟩ := mem_biUnion.mp hh
    have h1 : lower p u = r := (mem_filter.mp (mem_product.mp hw).1).2
    have h2 : lower p v = (2*r)⁻¹ := (mem_filter.mp (mem_product.mp hw).2).2
    have h2' : (2:ZMod p) ≠ 0 :=
      left_ne_zero_of_mul (by rw [lower_half p hp2]; exact one_ne_zero)
    have hu : lower p u ≠ 0 := h1.symm ▸ (mem_erase.mp hr).1
    have heq : 2*lower p u*lower p v = 1 := by
      rw [h1,h2]
      exact mul_inv_cancel₀ (mul_ne_zero h2' (mem_erase.mp hr).1)
    have hnot : ¬ (2*lower p v = 1 ∧ lower p u ≠ 1 ∧ lower p u ≠ -1) := by
      rintro ⟨hv,hnu,_⟩
      rw [mul_comm 2,mul_assoc,hv,mul_one] at heq
      exact hnu heq
    simp only [transport,hu,hnot,ite_false,Prod.mk.injEq] at he
    obtain ⟨eu,ev⟩ := he
    rw [eu,ev,map_natCast,map_natCast] at heq
    have hd : p ∣ 2*x*z-1 := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_mul,
        Nat.cast_mul,Nat.cast_ofNat,heq,sub_self]
    exact hlt.ne (((Nat.dvd_prime hq).mp hd).resolve_left (Fact.out : p.Prime).ne_one)
  · simp only [special,fibre,bad,liftSet,mem_product,mem_erase,mem_filter,mem_univ,
      true_and,neg_one_mul] at hsp
    have hu : lower p u ≠ 0 := fun h => hsp.1.2 (by rw [h,neg_zero]; exact IsSquare.zero)
    have hnu : lower p u ≠ -1 := fun h => hsp.1.2 (by rw [h,neg_neg]; exact IsSquare.one)
    have hv : 2*lower p v = 1 := by rw [hsp.2.2,lower_half p hp2]
    have hc := And.intro hv (And.intro hsp.1.1 hnu)
    simp only [transport,hu,ite_false] at he
    rw [ite_eq_left hc,Prod.mk.injEq] at he
    have hn : ¬IsSquare (x:ZMod p) := by
      rw [← map_natCast (lower p),← he.1,map_neg]
      exact hsp.1.2
    have hnd : ¬p ∣ x := fun hd => hn
      (by rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd]; exact IsSquare.zero)
    rw [he.2,map_natCast] at hv
    have h1 : ((2*z-1:ℕ):ZMod p)=0 := by
      rw [Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,hv,sub_self]
    have h2 : ((2*z-1:ℕ):ZMod (p^2))≠0 := by
      rw [Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,ne_eq,sub_eq_zero,
        ← he.2]
      intro he'
      apply hsp.2.1
      calc
        _ = (2*half p)*v := by rw [twice_half p hp2,one_mul]
        _ = half p*(2*v) := by ring
        _ = half p := by rw [he',mul_one]
    obtain ⟨hd,hv'⟩ := exact_factor p h1 h2
    exact hn (H.quot p hd hv' hnd)

end
end MooreDensity


