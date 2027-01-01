module

public import BaerMatrix
public import PlaneEdges

/-! Cutting a line from the completed incidence matrix gives affine blocks. -/

@[expose] public section
noncomputable section
namespace MooreGeometry

open Matrix Finset SharpMoore

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

/-- Support of the row indexed by u. -/
def rowBlock (M : Matrix I I ℤ) (u : I) : Finset I :=
  univ.filter (fun i => M u i = 1)

omit [DecidableEq I] in
private theorem mem_rowBlock (M : Matrix I I ℤ) (u i : I) :
    i ∈ rowBlock M u ↔ M u i = 1 := by simp [rowBlock]

omit [DecidableEq I] in
private theorem row_size (M : Matrix I I ℤ) (hbit : ∀ u i, M u i = 0 ∨ M u i = 1)
    (hrow : ∀ u, ∑ i, M u i = (k : ℤ) + 1) (u : I) : (rowBlock M u).card = k + 1 := by
  have hv (i : I) : M u i = if M u i = 1 then 1 else 0 := by
    rcases hbit u i with e | e <;> simp [e]
  have h : (k : ℤ) + 1 = (rowBlock M u).card := by
    rw [← hrow u,rowBlock,← sum_boole]
    exact sum_congr rfl fun i _ => hv i
  exact_mod_cast h.symm

private theorem intersect_one (M : Matrix I I ℤ)
    (hbit : ∀ u i, M u i = 0 ∨ M u i = 1)
    (hgram : M * Mᵀ = (k : ℤ) • (1 : Matrix I I ℤ) + unity I I)
    {u v : I} (huv : u ≠ v) : (rowBlock M u ∩ rowBlock M v).card = 1 := by
  have h : ∑ i, M u i * M v i = 1 := by
    have h := congrArg (fun N => N u v) hgram
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, ite_eq_right huv, smul_eq_mul, mul_zero, zero_add, unity, of_apply] using h
  have he : rowBlock M u ∩ rowBlock M v = univ.filter (fun i => M u i = 1 ∧ M v i = 1) := by
    ext i
    simp [rowBlock]
  have hcard : ((rowBlock M u ∩ rowBlock M v).card : ℤ) = 1 := by
    rw [he,← sum_boole]
    refine Eq.trans (sum_congr rfl ?_) h
    intro i _
    rcases hbit u i with e | e <;> rcases hbit v i with f | f <;> simp [e,f]
  exact_mod_cast hcard

/-- Any such square integer incidence matrix models a projective design.
Removing one row and its point set yields an affine plane. -/
theorem affine_of_matrix (M : Matrix I I ℤ)
    (hcard : Fintype.card I = k ^ 2 + k + 1)
    (hbit : ∀ u i, M u i = 0 ∨ M u i = 1)
    (hrow : ∀ u, ∑ i, M u i = (k : ℤ) + 1)
    (hgram : M * Mᵀ = (k : ℤ) • (1 : Matrix I I ℤ) + unity I I)
    (hdual : Mᵀ * M = (k : ℤ) • (1 : Matrix I I ℤ) + unity I I) :
    AffineBlocks k := by
  have hi : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let o := Classical.arbitrary I
  let P := (rowBlock M o)ᶜ
  let trace (u : I) := rowBlock M u \ rowBlock M o
  let L := (univ.erase o).image trace
  refine ⟨I, inferInstance, inferInstance, P, L, ?_, ?_, ?_⟩
  · unfold P
    rw [card_compl, hcard, row_size M hbit hrow o]
    omega
  · intro B hB
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hB
    refine ⟨fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2, ?_⟩
    have h1 := intersect_one M hbit hgram (mem_erase.mp hu).1
    have he := card_sdiff_add_card_inter (rowBlock M u) (rowBlock M o)
    rw [row_size M hbit hrow, h1] at he
    unfold trace
    omega
  · intro i hi j hj hne
    have h1 := intersect_one Mᵀ (fun u i => hbit i u)
      (by rw [transpose_transpose]; exact hdual : Mᵀ * Mᵀᵀ = (k : ℤ) • (1 : Matrix I I ℤ) +
        unity I I) hne
    obtain ⟨u,hu⟩ := card_eq_one.mp h1
    have hiff (w : I) : i ∈ rowBlock M w ∧ j ∈ rowBlock M w ↔ w = u := by
      rw [← mem_singleton, ← hu, mem_inter]
      simp only [mem_rowBlock, transpose_apply]
    obtain ⟨hiu,hju⟩ := (hiff u).mpr rfl
    have huo : u ≠ o := fun he => mem_compl.mp hi (he ▸ hiu)
    refine ⟨trace u, ⟨mem_image_of_mem _ (mem_erase.mpr ⟨huo,mem_univ _⟩),
      mem_sdiff.mpr ⟨hiu,mem_compl.mp hi⟩,mem_sdiff.mpr ⟨hju,mem_compl.mp hj⟩⟩, ?_⟩
    rintro B ⟨hb,hib,hjb⟩
    obtain ⟨w,_,rfl⟩ := mem_image.mp hb
    exact congrArg trace ((hiff w).mp ⟨(mem_sdiff.mp hib).1,(mem_sdiff.mp hjb).1⟩)

end MooreGeometry
end
