module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Rank and isotropy from a single factor of a prime

The image of the modular kernel of X under Y is totally isotropic for V
when Xᵀ U X = p Yᵀ V Y. No symmetry, parity, or invertibility assumptions
are needed to bound the rank of V in terms of the rank of X.
-/

@[expose] public section
namespace MooreArithmetic
open Matrix Module

variable {I : Type} [Fintype I]

section Lift

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
private theorem reduce_vector (A : Matrix I I ℤ) (x : I → ℤ) :
    Int.castRingHom (ZMod p) ∘ (A *ᵥ x) =
      A.map (Int.castRingHom (ZMod p)) *ᵥ (Int.castRingHom (ZMod p) ∘ x) :=
  funext (RingHom.map_mulVec _ A x)

private theorem lift_kernel_vector (X : Matrix I I ℤ) (z : I → ZMod p)
    (hz : X.map (Int.castRingHom (ZMod p)) *ᵥ z = 0) :
    ∃ x a : I → ℤ, Int.castRingHom (ZMod p) ∘ x = z ∧ X *ᵥ x = (p : ℤ) • a := by
  choose x hx using fun i => ZMod.intCast_surjective (z i)
  have hr : Int.castRingHom (ZMod p) ∘ x = z := funext hx
  have he : Int.castRingHom (ZMod p) ∘ (X *ᵥ x) = 0 := by
    rw [reduce_vector, hr, hz]
  have hd (i : I) : (p : ℤ) ∣ (X *ᵥ x) i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (congrFun he i)
  choose a ha using hd
  exact ⟨x, a, hr, funext ha⟩

private theorem gram_pair (A B : Matrix I I ℤ) (x y : I → ℤ) :
    x ⬝ᵥ (Aᵀ * B * A) *ᵥ y = (A *ᵥ x) ⬝ᵥ B *ᵥ (A *ᵥ y) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Two multiples of p on the left give a multiple of p². Cancelling
one p in the integers before reducing gives the orthogonality on the right. -/
theorem kernel_pair_zero (X Y U V : Matrix I I ℤ)
    (hg : Xᵀ * U * X = (p : ℤ) • (Yᵀ * V * Y)) (z w : I → ZMod p)
    (hz : X.map (Int.castRingHom (ZMod p)) *ᵥ z = 0)
    (hw : X.map (Int.castRingHom (ZMod p)) *ᵥ w = 0) :
    (Y.map (Int.castRingHom (ZMod p)) *ᵥ z) ⬝ᵥ
      V.map (Int.castRingHom (ZMod p)) *ᵥ (Y.map (Int.castRingHom (ZMod p)) *ᵥ w) = 0 := by
  obtain ⟨x, a, hx, ha⟩ := lift_kernel_vector p X z hz
  obtain ⟨y, b, hy, hb⟩ := lift_kernel_vector p X w hw
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have he := congrArg (fun M : Matrix I I ℤ => x ⬝ᵥ M *ᵥ y) hg
  rw [gram_pair, smul_mulVec, dotProduct_smul, gram_pair, ha, hb, mulVec_smul,
    smul_dotProduct, dotProduct_smul] at he
  have hv : (p : ℤ) ∣ ((Y *ᵥ x) ⬝ᵥ V *ᵥ (Y *ᵥ y)) :=
    ⟨a ⬝ᵥ U *ᵥ b, mul_left_cancel₀ hp he.symm⟩
  have hz' : Int.castRingHom (ZMod p) ((Y *ᵥ x) ⬝ᵥ V *ᵥ (Y *ᵥ y)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hv
  rwa [RingHom.map_dotProduct, reduce_vector, reduce_vector, reduce_vector, hx, hy] at hz'

/-- If the stack of X and Y has trivial modular kernel, the image under Y
of the modular kernel of X is an isotropic subspace of full nullity. -/
theorem isotropic_kernel_image (X Y U V : Matrix I I ℤ)
    (hg : Xᵀ * U * X = (p : ℤ) • (Yᵀ * V * Y))
    (hj : ∀ z : I → ZMod p, X.map (Int.castRingHom (ZMod p)) *ᵥ z = 0 →
      Y.map (Int.castRingHom (ZMod p)) *ᵥ z = 0 → z = 0) :
    ∃ W : Submodule (ZMod p) (I → ZMod p),
      (X.map (Int.castRingHom (ZMod p))).rank + finrank (ZMod p) W = Fintype.card I ∧
      ∀ x ∈ W, ∀ y ∈ W, x ⬝ᵥ V.map (Int.castRingHom (ZMod p)) *ᵥ y = 0 := by
  let f := Int.castRingHom (ZMod p)
  let L := (X.map f).mulVecLin
  let T := (Y.map f).mulVecLin.comp L.ker.subtype
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun x hx => Subtype.ext (hj x (LinearMap.mem_ker.mp x.property) hx)
  refine ⟨T.range, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hi]
    exact L.finrank_range_add_finrank_ker.trans (finrank_pi _)
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact kernel_pair_zero p X Y U V hg x y (LinearMap.mem_ker.mp x.property)
      (LinearMap.mem_ker.mp y.property)

end Lift

/-- A possibly singular bilinear form has rank at most twice the codimension
of any totally isotropic subspace. -/
theorem rank_bound_isotropic {K : Type} [Field K] (V : Matrix I I K)
    (W : Submodule K (I → K)) (hi : ∀ x ∈ W, ∀ y ∈ W, x ⬝ᵥ V *ᵥ y = 0) :
    V.rank + 2 * finrank K W ≤ 2 * Fintype.card I := by
  let b := finBasis K W
  let A : Matrix (Fin (finrank K W)) I K := of (W.subtype ∘ b)
  have hr : A.rank = finrank K W := by
    have ha : LinearIndependent K A.row :=
      b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    exact ha.rank_matrix.trans (Fintype.card_fin _)
  have he : A * (V * Aᵀ) = 0 := by
    ext i j
    exact hi _ (b i).property _ (b j).property
  have h₁ := Matrix.rank_add_rank_le_card_of_mul_eq_zero he
  have h₂ := Matrix.rank_mul_ge V Aᵀ
  rw [rank_transpose] at h₂
  omega

/-- The bound holds even when the right-hand form is singular modulo p. -/
theorem rank_twice (p : ℕ) [Fact p.Prime] (X Y U V : Matrix I I ℤ)
    (hg : Xᵀ * U * X = (p : ℤ) • (Yᵀ * V * Y))
    (hj : ∀ z : I → ZMod p, X.map (Int.castRingHom (ZMod p)) *ᵥ z = 0 →
      Y.map (Int.castRingHom (ZMod p)) *ᵥ z = 0 → z = 0) :
    (V.map (Int.castRingHom (ZMod p))).rank ≤
      2 * (X.map (Int.castRingHom (ZMod p))).rank := by
  obtain ⟨W, hw, hi⟩ := isotropic_kernel_image p X Y U V hg hj
  have hr := rank_bound_isotropic _ W hi
  omega

/-- For a nonsingular right-hand form the rank of X is at least half. -/
theorem rank_half [DecidableEq I] (p : ℕ) [Fact p.Prime] (X Y U V : Matrix I I ℤ)
    (hg : Xᵀ * U * X = (p : ℤ) • (Yᵀ * V * Y))
    (hd : (V.map (Int.castRingHom (ZMod p))).det ≠ 0)
    (hj : ∀ z : I → ZMod p, X.map (Int.castRingHom (ZMod p)) *ᵥ z = 0 →
      Y.map (Int.castRingHom (ZMod p)) *ᵥ z = 0 → z = 0) :
    Fintype.card I ≤ 2 * (X.map (Int.castRingHom (ZMod p))).rank :=
  (rank_of_det_ne_zero hd).symm.trans_le (rank_twice p X Y U V hg hj)

end MooreArithmetic
