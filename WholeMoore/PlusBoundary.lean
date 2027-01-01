module

public import BoundaryVariance
public import PlusAdmissible
public import PlusResidues

/-!
# Fixed nonsquare odd divisors and their complementary factors

Write m = xz with x odd nonsquare, z positive even. At fixed x the
quotient test uses x and excludes exact first powers dividing
q−(x−1). At fixed z the other quotient test uses 1−2z and excludes
exact first powers dividing q+1.
-/

@[expose] public section
noncomputable section
namespace MooreDensity
open Finset Filter Asymptotics Boundary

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

private theorem sparse_impossible {P : ℕ → Prop} (h : ∀ m, ¬P m) : Sparse P := by
  have he (X : ℕ) : selected P X = ∅ := by
    ext m; simp [selected,h]
  unfold Sparse
  simp only [he,card_empty,Nat.cast_zero]
  exact isLittleO_zero _ _

private theorem small_x (x : ℕ) :
    Sparse fun m => ∃ z, m=x*z ∧ 1<x ∧ Odd x ∧ Even z ∧ 0<z ∧ ¬IsSquare x ∧ PlusLocal x z := by
  by_cases hx : 1 < x ∧ Odd x ∧ ¬IsSquare x
  · obtain ⟨d,b,hd,hb,hpr⟩ := plus_progression hx.2.1 hx.2.2
    have hx' := hx.1
    let _ : NeZero d := ⟨hd.ne'⟩
    apply sparse_of_ap (a:=(x:ℤ)-1) (by omega) hb x
    rintro m _ ⟨z,rfl,-,-,-,hz,-,h⟩ p hp hc hlt he
    let _ : Fact p.Prime := ⟨hp⟩
    have heq : ↑(2*(x*z)-1:ℕ) - ((x:ℤ)-1) = ↑(x*(2*z-1):ℕ) := by
      rw [Nat.mul_sub x, mul_one, mul_left_comm x 2 z]
      have hzx := Nat.le_mul_of_pos_right x hz
      omega
    rw [heq,Int.natAbs_natCast] at he
    have hn := Nat.not_dvd_of_pos_of_lt hx'.pos hlt
    obtain ⟨hd,hv⟩ := exact_first hp hn he
    exact hpr p hp hc hlt (h.quot p hd hv hn)
  · apply sparse_impossible
    rintro _ ⟨_,-,h1,ho,-,-,hn,-⟩
    exact hx ⟨h1,ho,hn⟩

private theorem small_z (z : ℕ) :
    Sparse fun m => ∃ x, m=x*z ∧ 1<x ∧ Odd x ∧ Even z ∧ 0<z ∧ ¬IsSquare x ∧ PlusLocal x z := by
  by_cases hz : 0 < z
  · let _ : NeZero (4*(2*z-1)) := ⟨by omega⟩
    have hcop : (4*(2*z-1)-1).Coprime (4*(2*z-1)) :=
      (Nat.coprime_self_sub_left (by omega)).mpr (by simp)
    apply sparse_of_ap (a:=-1) (by decide) hcop (2*z)
    rintro m hm ⟨x,rfl,-,-,-,-,-,h⟩ p hp hc hlt he
    let _ : Fact p.Prime := ⟨hp⟩
    rw [plus_one hm,show 2*(x*z)=2*z*x by ring] at he
    obtain ⟨hd,hv⟩ := exact_first hp (Nat.not_dvd_of_pos_of_lt (by omega) hlt) he
    have hn := Nat.not_dvd_of_pos_of_lt (show 0<2*z-1 by omega) (show 2*z-1<p by omega)
    have ho : Odd (2*z-1) := Nat.odd_iff.mpr (by omega)
    apply minus_progression ho hc
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,neg_sub]
    exact h.left p hd hv hn
  · apply sparse_impossible
    rintro _ ⟨_,-,-,-,-,h,-⟩
    exact hz h

def plusBoundary (T X : ℕ) : Finset ℕ :=
  selected (fun m => ∃ x z, m=x*z ∧ 1<x ∧ Odd x ∧ Even z ∧ 0<z ∧ ¬IsSquare x ∧
    PlusLocal x z ∧ (x<T ∨ z<T)) X

theorem mem_plusBoundary {m T X : ℕ} :
    m ∈ plusBoundary T X ↔ 1 ≤ m ∧ m ≤ X ∧ (2*m-1).Prime ∧
      ∃ x z, m=x*z ∧ 1<x ∧ Odd x ∧ Even z ∧ 0<z ∧ ¬IsSquare x ∧ PlusLocal x z ∧
      (x<T ∨ z<T) := by
  rw [plusBoundary,mem_selected,mem_Icc,and_assoc]

theorem plus_fixed_little (T : ℕ) :
    (fun X : ℕ => ((plusBoundary T X).card : ℝ)) =o[atTop]
    (fun X : ℕ => (X:ℝ) / Real.log X) := by
  have h := (sparse_exists_lt small_x T).or (sparse_exists_lt small_z T)
  apply h.mono (P:=fun m => ∃ x z, m=x*z ∧ 1<x ∧ Odd x ∧ Even z ∧ 0<z ∧ ¬IsSquare x ∧
    PlusLocal x z ∧ (x<T ∨ z<T))
  rintro m ⟨x,z,he,hx,hxo,hze,hz,hn,hl,ht|ht⟩
  · exact Or.inl ⟨x,ht,z,he,hx,hxo,hze,hz,hn,hl⟩
  · exact Or.inr ⟨z,ht,x,he,hx,hxo,hze,hz,hn,hl⟩

end MooreDensity
end
