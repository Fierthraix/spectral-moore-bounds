module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace SharpMoore

open Matrix Module

variable {I J A B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]

section ZMod

variable {p : ℕ} [Fact p.Prime]

omit [Fintype I] in
private theorem reduce_mulVec (p : ℕ) (M : Matrix I J ℤ) (x : J → ℤ) :
    (Int.castRingHom (ZMod p)) ∘ (M *ᵥ x) =
      M.map (Int.castRingHom (ZMod p)) *ᵥ ((Int.castRingHom (ZMod p)) ∘ x) :=
  funext (RingHom.map_mulVec _ M x)

/-- A split epimorphism over ℤ admits exact kernel lifts after reduction. -/
theorem kernel_lift [DecidableEq A] (S : Matrix A J ℤ) (R : Matrix J A ℤ)
    (hR : S * R = 1) (x : J → ZMod p)
    (hx : S.map (Int.castRingHom (ZMod p)) *ᵥ x = 0) :
    ∃ X : J → ℤ, Int.castRingHom (ZMod p) ∘ X = x ∧ S *ᵥ X = 0 := by
  let f := Int.castRingHom (ZMod p)
  choose y hy using fun i => ZMod.intCast_surjective (x i)
  have hy' : f ∘ y = x := funext hy
  refine ⟨y - R *ᵥ (S *ᵥ y),?_,?_⟩
  · have hz : f ∘ (R *ᵥ (S *ᵥ y)) = 0 := by
      rw [show f = Int.castRingHom (ZMod p) from rfl,reduce_mulVec,reduce_mulVec,
        show Int.castRingHom (ZMod p) ∘ y = x from hy',hx,mulVec_zero]
    funext i
    change f (y i - (R *ᵥ S *ᵥ y) i) = _
    rw [map_sub,show f (y i) = x i from hy i,
      show f ((R *ᵥ S *ᵥ y) i) = 0 from congrFun hz i,sub_zero]
  · rw [mulVec_sub,mulVec_mulVec,hR,one_mulVec,sub_self]

omit [Fintype I] in
private theorem divide_zero_mod (x : I → ℤ)
    (hx : Int.castRingHom (ZMod p) ∘ x = 0) :
    ∃ y : I → ℤ, x = (p : ℤ) • y := by
  have ht (i : I) : (p : ℤ) ∣ x i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (congrFun hx i)
  choose y hy using ht
  exact ⟨y,funext hy⟩

omit [Fintype I] in
private theorem cancel_p (p : ℕ) [Fact p.Prime] {x y : I → ℤ}
    (h : (p:ℤ) • x = (p:ℤ) • y) : x = y := by
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  exact funext fun i => mul_left_cancel₀ hp (congrFun h i)

omit [Fintype B] in
/-- Divide the image of an integral lift by p. The transpose takes the resulting
vector back to u times the original one, and it remains in the other kernel. -/
theorem stack_kernel_lift [DecidableEq J] [DecidableEq A] (N : Matrix I J ℤ)
    (S : Matrix A J ℤ) (T : Matrix B I ℤ) (C : Matrix A A ℤ)
    (Q : Matrix B A ℤ) (R : Matrix J A ℤ) (u : ℤ) (hu : (u : ZMod p) ≠ 0)
    (hR : S*R = 1) (hg : Nᵀ*N = ((p:ℤ)*u) • 1 + Sᵀ*C*S) (hq : T*N = Q*S)
    (x : J → ZMod p) (hx : N.map (Int.castRingHom (ZMod p)) *ᵥ x = 0)
    (hs : S.map (Int.castRingHom (ZMod p)) *ᵥ x = 0) :
    ∃ y : I → ZMod p, Nᵀ.map (Int.castRingHom (ZMod p)) *ᵥ y = x ∧
      T.map (Int.castRingHom (ZMod p)) *ᵥ y = 0 := by
  obtain ⟨X,hX,hSX⟩ := kernel_lift S R hR x hs
  have hN : Int.castRingHom (ZMod p) ∘ (N *ᵥ X) = 0 := by
    rw [reduce_mulVec,hX,hx]
  obtain ⟨Y,hY⟩ := divide_zero_mod _ hN
  have hty : T *ᵥ Y = 0 := by
    apply cancel_p p
    rw [← mulVec_smul,← hY,mulVec_mulVec,hq,← mulVec_mulVec,hSX,mulVec_zero,smul_zero]
  have hny : Nᵀ *ᵥ Y = u • X := by
    apply cancel_p p
    rw [← mulVec_smul,← hY,mulVec_mulVec,hg,add_mulVec,smul_mulVec,one_mulVec,
      ← mulVec_mulVec,hSX,mulVec_zero,add_zero,smul_smul]
  refine ⟨(u : ZMod p)⁻¹ • (Int.castRingHom (ZMod p) ∘ Y),?_,?_⟩
  · have huX : Int.castRingHom (ZMod p) ∘ (u • X) = (u : ZMod p) • x := by
      rw [← hX]
      funext i
      change ((u * X i : ℤ) : ZMod p) = (u : ZMod p) * (X i : ZMod p)
      rw [Int.cast_mul]
    rw [mulVec_smul,← reduce_mulVec,hny,huX,inv_smul_smul₀ hu]
  · rw [mulVec_smul,← reduce_mulVec,hty]
    simp [Function.comp_def,hu]
    rfl

omit [Fintype A] in
/-- Inject the kernel of the first stack together with the codomain of T
into the range of the second stack. -/
theorem stack_rank_bound {K : Type} [Field K] [DecidableEq B]
    (N : Matrix I J K) (M : Matrix J I K) (S : Matrix A J K)
    (T : Matrix B I K) (U : Matrix I B K) (hU : T*U = 1)
    (hf : ∀ x, N *ᵥ x = 0 → S *ᵥ x = 0 → ∃ y, M *ᵥ y = x ∧ T *ᵥ y = 0) :
    Fintype.card J + Fintype.card B ≤
      (fromRows N S).rank + (fromRows M T).rank := by
  let L := (fromRows N S).mulVecLin
  let D := (fromRows M T).mulVecLin
  let f : L.ker × (B → K) →ₗ[K] (J ⊕ B → K) :=
    { toFun := fun z => Sum.elim ((z.1 : J → K) + M *ᵥ U *ᵥ z.2) z.2
      map_add' := by
        intro x y
        funext j
        cases j <;> simp [mulVec_add,add_add_add_comm]
      map_smul' := by
        intro c x
        funext j
        cases j <;> simp [mulVec_smul,mul_add] }
  have hmem (z : L.ker × (B → K)) : f z ∈ D.range := by
    obtain ⟨x,b⟩ := z
    have h := LinearMap.mem_ker.mp x.property
    change fromRows N S *ᵥ (x : J → K) = 0 at h
    rw [fromRows_mulVec] at h
    obtain ⟨y,hy,ht⟩ := hf (x : J → K) (funext fun i => congrFun h (.inl i))
      (funext fun a => congrFun h (.inr a))
    refine LinearMap.mem_range.mpr ⟨y + U *ᵥ b,?_⟩
    change fromRows M T *ᵥ (y + U *ᵥ b) = Sum.elim ((x : J → K) + M *ᵥ U *ᵥ b) b
    rw [fromRows_mulVec,mulVec_add,mulVec_add,hy,ht,zero_add,
      mulVec_mulVec b T U,hU,one_mulVec]
  have hi : Function.Injective (f.codRestrict D.range hmem) := by
    rintro ⟨x,b⟩ ⟨y,c⟩ h
    have he : f (x,b) = f (y,c) := congrArg Subtype.val h
    have hbc : b = c := funext fun i => congrFun he (.inr i)
    subst c
    have hxy : (x : J → K) + M *ᵥ U *ᵥ b = (y : J → K) + M *ᵥ U *ᵥ b :=
      funext fun i => congrFun he (.inl i)
    have h' : x = y := Subtype.ext (add_right_cancel hxy)
    rw [h']
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  have hl := L.finrank_range_add_finrank_ker
  rw [Module.finrank_prod,Module.finrank_pi] at hr
  rw [Module.finrank_pi] at hl
  change Fintype.card J + Fintype.card B ≤
    finrank K L.range + finrank K D.range
  omega

/-- Modular rank lower bound for the incidence matrix with group sums appended.
The Gram and intertwining identities are needed only in the displayed direction. -/
theorem stack_rank_lift [DecidableEq J] [DecidableEq A] [DecidableEq B]
    (N : Matrix I J ℤ) (S : Matrix A J ℤ) (T : Matrix B I ℤ) (C : Matrix A A ℤ)
    (Q : Matrix B A ℤ) (R : Matrix J A ℤ) (U : Matrix I B ℤ)
    (u : ℤ) (hu : (u : ZMod p) ≠ 0)
    (hR : S*R = 1) (hU : T*U = 1)
    (hg : Nᵀ*N = ((p:ℤ)*u) • 1 + Sᵀ*C*S) (hq : T*N = Q*S) :
    Fintype.card J + Fintype.card B ≤
      (fromRows (N.map (Int.castRingHom (ZMod p))) (S.map (Int.castRingHom (ZMod p)))).rank +
      (fromRows (Nᵀ.map (Int.castRingHom (ZMod p))) (T.map (Int.castRingHom (ZMod p)))).rank := by
  apply stack_rank_bound _ _ _ _ (U.map (Int.castRingHom (ZMod p)))
  · rw [← Matrix.map_mul,hU]
    ext i j
    simp [Matrix.one_apply,apply_ite]
  · exact stack_kernel_lift N S T C Q R u hu hR hg hq

end ZMod
end SharpMoore
