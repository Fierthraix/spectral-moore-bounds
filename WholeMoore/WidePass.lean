module

public import WideParam
public import LogRows
public import PrimeScales

/-!
# Charging the local weight to prime factors of the predecessor
-/

@[expose] public section
namespace MooreDensity.DetBox.Wide
noncomputable section


open Finset
open scoped Classical

def hit (k p : ℕ) : ℝ := if p ∣ k-1 then 1/2 else 0

def ordinary (C : ℝ) (k : ℕ) : Prop :=
  ∀ m : ℕ, (2:ℝ)^omegaCount (k-1) m ≤ C*(1+(m:ℝ))^(37/50:ℝ)

theorem pass {k a b u y v x : ℕ} (G : Grid k a b u y v x) (p : ℕ) [Fact p.Prime] :
    ¬wideFails (signA k a b) (signB b) p u y x := by
  have hh (a : ℕ) : exactP p a ↔ p ∣ a ∧ ¬p^2 ∣ a := by
    rw [exactP,map_natCast,ne_eq,ZMod.natCast_eq_zero_iff,ZMod.natCast_eq_zero_iff]
  simp only [wideFails,fails,← Nat.cast_add,hh,map_natCast]
  rintro (((⟨⟨h,h'⟩,hn⟩ | ⟨⟨h,h'⟩,hn⟩ | ⟨⟨h,h'⟩,hn⟩)) | ⟨⟨h,h'⟩,hn⟩)
  · exact hn (G.first p h h')
  · exact hn (by rw [Nat.cast_add]; exact G.second p h h')
  · exact hn (G.third p h h')
  · exact hn (G.middle p h h')

theorem hit_weight {k a b u y v x : ℕ} (G : Grid k a b u y v x) (p : ℕ) [Fact p.Prime] :
    wideWeight (signA k a b) (signB b) p u y v x = hit k p := by
  have hd' : (u:R p)*x=v*y+1 := by
    rw [← Nat.cast_mul,G.det,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  have hh : reduce p ((x:R p)*(u+y))=1 ↔ p ∣ k-1 := by
    have hk : 1 ≤ k := by
      obtain ⟨hu,_,_,hx⟩ := G.pos
      rw [G.degree]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [← Nat.cast_add,← Nat.cast_mul,←G.degree,map_natCast,
      ← ZMod.natCast_eq_zero_iff,Nat.cast_sub hk,Nat.cast_one,sub_eq_zero]
  simp only [wideWeight,wideRaw,sub_eq_iff_eq_add,hd',add_comm (1:R p),↓reduceIte,
    pass G p,hh,hit]

theorem normal_cost {k m : ℕ} {C : ℝ} (h : ordinary C k) (P : Finset ℕ)
    (hP : P ⊆ (2^m:ℕ).primesLE) :
    1 ≤ C*(1+(m:ℝ))^(37/50:ℝ)*Soft.survive P (hit k) := by
  let Q := P.filter (fun p => p ∣ k-1)
  have hs : Soft.survive P (hit k) = (1/2:ℝ)^Q.card := by
    unfold Soft.survive
    rw [← prod_const]
    unfold Q
    rw [prod_filter]
    exact prod_congr rfl fun p _ => by unfold hit; split <;> norm_num
  have hc : Q.card ≤ omegaCount (k-1) m := card_le_card (filter_subset_filter _ hP)
  rw [hs,one_div,inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
  exact le_trans (pow_le_pow_right₀ (by norm_num) hc) (h m)

end
end MooreDensity.DetBox.Wide

