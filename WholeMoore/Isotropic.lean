module

public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Signed determinant obstruction from a totally isotropic subspace

The proof works over any field and permits singular forms.
Two determinant-preserving row shears triangularize a Gram matrix
whose upper-left half block vanishes.
-/

@[expose] public section
namespace SharpMoore
open Matrix Module
variable {K V : Type} [Field K] [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem adapted_half_basis (W : Submodule K (V → K)) (h : ℕ)
    (hd : Fintype.card V = 2*h) (hw : h ≤ finrank K W) :
    ∃ b : Basis (Fin h ⊕ Fin h) K (V → K), ∀ i, b (.inl i) ∈ W := by
  classical
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank hw
  let U := Submodule.span K (Set.range (W.subtype ∘ v))
  have hu : U ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (v j).property
  have hU : finrank K U = h := by
    simpa [U] using finrank_span_eq_card (hv.map' W.subtype (Submodule.ker_subtype W))
  obtain ⟨R,hR⟩ := Submodule.exists_isCompl U
  have hdim : finrank K R = h := by
    have hh := Submodule.finrank_add_eq_of_isCompl hR
    rw [hU,finrank_pi,hd] at hh
    omega
  let bU := finBasisOfFinrankEq K U hU
  let bR := finBasisOfFinrankEq K R hdim
  refine ⟨(bU.prod bR).map (U.prodEquivOfIsCompl R hR),fun i => ?_⟩
  simpa [Basis.map_apply,Submodule.coe_prodEquivOfIsCompl'] using hu (bU i).property

theorem half_block_det (B D : Matrix V V K) :
    (fromBlocks 0 B Bᵀ D).det = (-1 : K) ^ Fintype.card V * B.det ^ 2 := by
  let E := (1 : Matrix V V K)
  have he : fromBlocks E 0 (-E) E * (fromBlocks E E 0 E * fromBlocks 0 B Bᵀ D) =
      fromBlocks Bᵀ (B+D) 0 (-B) := by
    simp [E,fromBlocks_multiply,add_comm]
  have ht := congrArg Matrix.det he
  rw [det_mul,det_mul,det_fromBlocks_zero₁₂,det_fromBlocks_zero₂₁,
      det_fromBlocks_zero₂₁,det_neg,det_transpose] at ht
  simp [E] at ht
  rw [ht]
  ring

/-- The determinant of any symmetric form with a half-dimensional
totally isotropic subspace has the square class of the alternating sign.
No assumption of nondegeneracy is needed. -/
theorem isotropic_square (A : Matrix V V K) (W : Submodule K (V → K)) (h : ℕ)
    (hd : Fintype.card V = 2*h) (hw : h ≤ finrank K W) (hs : A.IsSymm)
    (hi : ∀ x ∈ W, ∀ y ∈ W, x ⬝ᵥ A *ᵥ y = 0) :
    IsSquare ((-1 : K)^h * A.det) := by
  classical
  obtain ⟨b,hb⟩ := adapted_half_basis W h hd hw
  let e : V ≃ (Fin h ⊕ Fin h) := Fintype.equivOfCardEq (by simp [hd,two_mul])
  let P : Matrix V V K := of (b.reindex e.symm)
  have hp : P.det ≠ 0 := by
    apply nonsingular_iff_det_ne_zero.mp
    exact Nonsingular.of_linearIndependent_row (b.reindex e.symm).linearIndependent
  let T := reindex e e (P * (A * Pᵀ))
  have t (i j : Fin h ⊕ Fin h) : T i j = b i ⬝ᵥ A *ᵥ b j := by
    change (b.reindex e.symm) (e.symm i) ⬝ᵥ A *ᵥ (b.reindex e.symm) (e.symm j) = _
    rw [Basis.reindex_apply,Basis.reindex_apply]
    simp
  have sym (i j : Fin h ⊕ Fin h) : T i j = T j i := by
    rw [t,t,dotProduct_mulVec,← mulVec_transpose,hs.eq,dotProduct_comm]
  let B := of (fun i j => T (.inl i) (.inr j))
  let D := of (fun i j => T (.inr i) (.inr j))
  have ht : T = fromBlocks 0 B Bᵀ D := by
    ext (i|i) (j|j)
    · rw [t]
      exact hi _ (hb i) _ (hb j)
    · rfl
    · exact sym _ _
    · rfl
  have ht' : P.det * (A.det * P.det) = (-1 : K)^h * B.det^2 := by
    have he := congrArg Matrix.det ht
    rw [half_block_det,Fintype.card_fin] at he
    unfold T at he
    rwa [det_reindex_self,det_mul,det_mul,det_transpose] at he
  refine ⟨B.det / P.det,?_⟩
  have hh : (-1 : K)^h * (-1)^h = 1 := by rw [← mul_pow]; simp
  field_simp
  calc
    _ = (-1 : K)^h * (P.det * (A.det * P.det)) := by ring
    _ = _ := by rw [ht',← mul_assoc,hh]; ring

end SharpMoore
