module

public import EucPull
public import EucPoints

/-!
# A crude count for the Euclidean recursion

The first column (u,v) and the quotient y/u determine the second
column. Apply the row parametrization to the transpose after adding
the first column to the second. This accommodates y=0 as well.
-/

@[expose] public section
namespace MooreDensity.DetBox.Euclid
open Finset

private theorem column_seed {u y v x : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hd : u*x=v*y+1) :
    seedA false u v + (↑(y/u:ℕ):ℤ)*u = y ∧
    seedB false u v + (↑(y/u:ℕ):ℤ)*v = x := by
  have hs : u*(x+v)=(y+u)*v+1 := by
    rw [mul_add,hd]
    ring
  have hc := row_coordinates false u v (y+u) (x+v) hu hv (by omega) (by omega) hs
  simp only [Bool.false_eq_true,↓reduceIte,Nat.add_div_right _ hu,
    Int.natCast_add,Int.natCast_one,add_mul,one_mul] at hc
  constructor <;> omega

private theorem crude_aux (F : ℕ → ℕ → ℕ → ℕ → ℕ) (A B Y : ℕ)
    (S : Finset ℕ)
    (h : ∀ k ∈ S, ∃ u y v x : ℕ, 0<u ∧ 0<v ∧ u ≤ A ∧ v ≤ B ∧
      y ≤ Y*u ∧ u*x=v*y+1 ∧ F u y v x = k) :
    S.card ≤ A*B*(Y+1) := by
  let box := (Icc 1 A ×ˢ Icc 1 B) ×ˢ range (Y+1)
  let read (z : (ℕ × ℕ) × ℕ) :=
    let u := z.1.1
    let v := z.1.2
    let t := z.2
    F u (seedA false u v + (t:ℤ)*u).toNat v (seedB false u v + (t:ℤ)*v).toNat
  have hsub : S ⊆ box.image read := by
    intro k hk
    obtain ⟨u,y,v,x,hu,hv,hA,hB,hy,hd,hk⟩ := h k hk
    have ht : y/u ≤ Y := (Nat.div_le_div_right hy).trans
      (le_of_eq (Nat.mul_div_cancel Y hu))
    obtain ⟨ha,hb⟩ := column_seed hu hv hd
    apply mem_image.mpr
    refine ⟨((u,v),y/u),mem_product.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨hu,hA⟩,mem_Icc.mpr ⟨hv,hB⟩⟩, mem_range.mpr (by omega)⟩,?_⟩
    simp only [read,ha,hb,Int.toNat_natCast,hk]
  exact (card_le_card hsub).trans (card_image_le.trans (by simp [box]))

theorem crude (l : Path) (e n : ℤ) (A B Y : ℕ) (S : Finset ℕ)
    (h : ∀ k ∈ S, ∃ u y v x : ℕ, 0<u ∧ 0<v ∧ u ≤ A ∧ v ≤ B ∧
      y ≤ Y*u ∧ u*x=v*y+1 ∧ pull (works e n k) l u y v x) :
    S.card ≤ A*B*(Y+1) := by
  apply crude_aux (pull degree l)
  intro k hk
  obtain ⟨u,y,v,x,hu,hv,hA,hB,hy,hd,hg⟩ := h k hk
  exact ⟨u,y,v,x,hu,hv,hA,hB,hy,hd,pull_degree l k u y v x e n hg⟩

end MooreDensity.DetBox.Euclid

