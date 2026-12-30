module

public import SignedFamily
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Certificates of minimal dimension

A section of the map onto its image gives a projection onto the kernel.
Expressing that projection in a basis of the kernel produces a family
certificate with exactly the nullity many columns.
-/

@[expose] public section
namespace MooreArithmetic
open Matrix
noncomputable section

private theorem factor_projection {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Matrix ι ι (ZMod 2)) :
    ∃ (U : Matrix ι (Fin (Module.finrank (ZMod 2) (LinearMap.ker L.toLin'))) (ZMod 2))
      (B : Matrix ι ι (ZMod 2))
      (V : Matrix (Fin (Module.finrank (ZMod 2) (LinearMap.ker L.toLin'))) ι (ZMod 2)),
      B * L = 1 - U * V := by
  let f := L.toLin'
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨b, hb⟩ := g.exists_extend
  have hf (x : ι → ZMod 2) : f (b (f x)) = f x := by
    have h1 := LinearMap.congr_fun hb (f.rangeRestrict x)
    have h2 := LinearMap.congr_fun hg (f.rangeRestrict x)
    change b (f x) = g (f.rangeRestrict x) at h1
    rw [h1]
    exact congrArg Subtype.val h2
  let P := LinearMap.id - b.comp f
  have hk : ∀ x, P x ∈ LinearMap.ker f := by
    intro x
    rw [LinearMap.mem_ker]
    change f (x - b (f x)) = 0
    rw [map_sub, hf, sub_self]
  let e := (Module.finBasis (ZMod 2) (LinearMap.ker f)).equivFun
  let u := (LinearMap.ker f).subtype.comp e.symm.toLinearMap
  let v := e.toLinearMap.comp (P.codRestrict (LinearMap.ker f) hk)
  have huv : u.comp v = P := by
    apply LinearMap.ext
    intro x
    change (e.symm (e (P.codRestrict (LinearMap.ker f) hk x))).val = P x
    rw [LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨LinearMap.toMatrix' u, LinearMap.toMatrix' b, LinearMap.toMatrix' v, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, map_sub, Matrix.toLin'_one, Matrix.toLin'_mul,
    Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix', huv]
  exact (sub_sub_cancel LinearMap.id (b.comp f)).symm

/-- Nullity of the signed binary Laplacian. -/
def signedNullity (k : ℕ) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.ker (signedLap k.primeFactors).toLin')

/-- A certificate always exists with one generator per kernel dimension. -/
theorem exists_nullity_certificate (k : ℕ) :
    ∃ U : Matrix k.primeFactors (Fin (signedNullity k)) (ZMod 2), FamilyCertificate k U :=
  factor_projection (signedLap k.primeFactors)

/-- The size bound can be written using the ordinary binary matrix rank. -/
theorem signedNullity_add_rank (k : ℕ) :
    signedNullity k + (signedLap k.primeFactors).rank = k.primeFactors.card := by
  let L := signedLap k.primeFactors
  have h := L.toLin'.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_coe] at h
  rw [add_comm]
  exact h

/-- Every admissible certificate uses at least as many columns as the nullity. -/
theorem FamilyCertificate.nullity_le {k d : ℕ}
    {U : Matrix k.primeFactors (Fin d) (ZMod 2)} (hcert : FamilyCertificate k U) :
    signedNullity k ≤ d := by
  have hle : LinearMap.ker (signedLap k.primeFactors).toLin' ≤ LinearMap.range U.toLin' := by
    intro x hx
    by_cases hz : x = 0
    · rw [hz]
      exact Submodule.zero_mem _
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx
    obtain ⟨z, _, he⟩ := hcert.coordinates hx hz
    exact LinearMap.mem_range.mpr ⟨z, he⟩
  have h := (Submodule.finrank_mono hle).trans U.toLin'.finrank_range_le
  rw [Module.finrank_pi, Fintype.card_fin] at h
  exact h

end
end MooreArithmetic
