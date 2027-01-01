module

public import WideOrient
public import PreProduct

/-!
# Primitive first residues and the two independent parameters
-/

@[expose] public section
namespace MooreDensity.DetBox.Wide
noncomputable section


open Finset
open scoped Classical

def initial (f : Bool) (m : ℕ) : Finset (ℕ × ℕ) :=
  (range m ×ˢ range m).filter fun z =>
    z.1*z.2+(if f then 0 else 1) ≡ (if f then 1 else 0) [MOD m]

variable {f : Bool} {m : ℕ} {z : ℕ × ℕ}

theorem cop_initial (h : z ∈ initial f m) : z.2.Coprime m := by
  have he := (mem_filter.mp h).2
  let d := z.2.gcd m
  have hu : z.1*z.2 ≡ 0 [MOD d] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
  have hv := he.of_dvd (show d ∣ m from Nat.gcd_dvd_right _ _)
  apply Nat.eq_one_of_dvd_one
  apply Nat.modEq_zero_iff_dvd.mp
  cases f <;> simp only [Bool.false_eq_true,↓reduceIte,add_zero] at hv
  · exact (show z.1*z.2+1 ≡ 1 [MOD d] by simpa using hu.add_right 1).symm.trans hv
  · exact hv.symm.trans hu

theorem count_initial (f : Bool) (m : ℕ) : (initial f m).card ≤ m := by
  apply le_trans _ (card_range m).le
  refine card_le_card_of_injOn Prod.snd (fun z hz => (mem_product.mp (mem_filter.mp hz).1).2) ?_
  rintro ⟨r,s⟩ hr ⟨a,b⟩ ha (h : s=b)
  subst b
  have hc : s.Coprime m := cop_initial hr
  obtain ⟨hr,h₁⟩ := mem_filter.mp hr
  obtain ⟨ha,h₂⟩ := mem_filter.mp ha
  have hs : r*s ≡ a*s [MOD m] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (h₁.trans h₂.symm)
  have hh := Nat.ModEq.cancel_right_of_coprime hc.symm hs
  exact Prod.ext (hh.eq_of_lt_of_lt (mem_range.mp (mem_product.mp hr).1)
    (mem_range.mp (mem_product.mp ha).1)) rfl

theorem initial_mem (f : Bool) (m r s t : ℕ) (hm : 0<m)
    (h : if f then r*s=t*m+1 else t*m=r*s+1) :
    (r%m,s%m) ∈ initial f m := by
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm),
    mem_range.mpr (Nat.mod_lt _ hm)⟩,?_⟩
  have hz : t*m ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have h₁ := (Nat.mod_modEq r m).mul (Nat.mod_modEq s m)
  cases f <;> simp only [Bool.false_eq_true,↓reduceIte,add_zero] at h ⊢
  · exact (h₁.add_right 1).trans (h ▸ hz : r*s+1 ≡ 0 [MOD m])
  · apply h₁.trans
    rw [h]
    simp

def high (m t : ℕ) := (t/m)%m
def offset (m r i : ℕ) := r+m*i

theorem expansion (m t : ℕ) :
    t = offset m (t%m) (high m t)+m^2*(t/m^2) := by
  have he : t/m = (t/m)%m + m*(t/m^2) := by
    rw [sq,← Nat.div_div_eq_div_mul,Nat.mod_add_div]
  unfold offset high
  calc
    _ = t%m + m*(t/m) := (Nat.mod_add_div _ _).symm
    _ = _ := by
      conv_lhs => rw [he]
      ring

def firstU (m : ℕ) (z : ℕ × ℕ) := (z.1*z.2+1)/m

def pre (f : Bool) (e n : ℤ) (m : ℕ) (z : ℕ × ℕ) :=
  if f then range m ×ˢ range m else preProduct e n m (firstU m z) z.2 z.1

theorem reduce_u {u v y : ℕ} (hm : 0<m) (h : u*m=v*y+1) :
    u ≡ firstU m (v%m,y%m) + high m v*(y%m) + high m y*(v%m) [MOD m] := by
  have hh : u*m = (v%m)*(y%m)+1 + m*((v/m)*(y%m)+(y/m)*(v%m)+m*(v/m)*(y/m)) := by
    rw [h]
    calc
      _ = (v%m+m*(v/m))*(y%m+m*(y/m))+1 := by rw [Nat.mod_add_div,Nat.mod_add_div]
      _ = _ := by ring
  have hd := congrArg (fun t => t/m) hh
  rw [Nat.mul_div_cancel _ hm,Nat.add_mul_div_left _ _ hm] at hd
  unfold firstU high
  calc
    u ≡ (v%m*(y%m)+1)/m+((v/m)*(y%m)+(y/m)*(v%m)+0) [MOD m] := by
      rw [hd]
      exact Nat.ModEq.add_left _ (Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)))
    _ ≡ _ [MOD m] := by
      rw [add_zero,add_assoc]
      exact Nat.ModEq.add_left _ (((Nat.mod_modEq _ _).symm.mul_right _).add
        ((Nat.mod_modEq _ _).symm.mul_right _))

end
end MooreDensity.DetBox.Wide

