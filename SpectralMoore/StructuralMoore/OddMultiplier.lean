module

public import BlockScale
public import Saturate
public import HalfRank
/-!
# A signed determinant obstruction for every odd prime valuation
-/

@[expose] public section
namespace MooreArithmetic
noncomputable section
open Matrix SharpMoore SharpMoore.General


variable {I : Type} [Fintype I] [DecidableEq I]

/-- The multiplier may contain an arbitrarily large square factor. Only the
parity of its valuation matters. A singular reduction gives the zero square. -/
theorem odd_multiplier (U X : Matrix I I ℤ) (d : ℤ) (hU : U.IsSymm)
    (hg : Xᵀ * U * X = d • U) (p : ℕ) [Fact p.Prime] (u : ℤ) (v h : ℕ)
    (hd : Fintype.card I = 2*h) (hf : d = (p:ℤ)^(2*v+1)*u) (hu : (u:ZMod p) ≠ 0) :
    IsSquare ((-1:ZMod p)^h * (U.map (Int.castRingHom (ZMod p))).det) := by
  let f := Int.castRingHom (ZMod p)
  by_cases hz : (U.map f).det = 0
  · rw [hz,mul_zero]
    exact ⟨0,by simp⟩
  have hz' : U.det ≠ 0 := by
    intro he
    apply hz
    change (f.mapMatrix U).det = 0
    rw [← f.map_det,he,map_zero]
  have hp := (Fact.out : Nat.Prime p).pos
  have hdu : d ≠ 0 := by
    have h : u ≠ 0 := fun e => hu (by rw [e,Int.cast_zero])
    rw [hf]
    exact mul_ne_zero (pow_ne_zero _ (by positivity)) h
  have hx : X.det ≠ 0 := by
    intro he
    have e := congrArg Matrix.det hg
    rw [det_mul,he,mul_zero,det_smul] at e
    exact mul_ne_zero (pow_ne_zero _ hdu) hz' e.symm
  let Y := (p:ℤ)^v • (1 : Matrix I I ℤ)
  let V := u • U
  have e : Xᵀ * U * X = (p:ℤ) • (Yᵀ * V * Y) := by
    unfold Y V
    rw [hg,transpose_smul,transpose_one,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,
      Matrix.mul_one,smul_smul,smul_smul,smul_smul,hf]
    congr 1
    ring
  have hv : (V.map f).det ≠ 0 := by
    unfold V
    rw [Matrix.map_smul' f _ _ (map_mul f),det_smul]
    exact mul_ne_zero (pow_ne_zero _ hu) hz
  obtain ⟨A,B,_,hab,hj⟩ := saturate (p:=p) X Y U V hx e
  have hr := rank_half p A B U V hab hv hj
  have hA : (A.map f)ᵀ * U.map f * A.map f = 0 := by
    have h0 : f (p:ℤ) = 0 := by simp [f]
    rw [← transpose_map,← Matrix.map_mul,← Matrix.map_mul,hab,
      Matrix.map_smul' f _ _ (map_mul f),h0,zero_smul]
  apply isotropic_square (U.map f) (A.map f).mulVecLin.range h hd _ (hU.map f)
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [mulVecLin_apply,mulVecLin_apply,dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec y (U.map f) (A.map f),
      mulVec_mulVec,← Matrix.mul_assoc,hA,zero_mulVec,zero_dotProduct]
  · change h ≤ (A.map f).rank
    unfold f
    omega

variable {A : Type} [Fintype A] [DecidableEq A]

theorem direct (N : Matrix I I ℤ) (S T : Matrix A I ℤ) (C Q : Matrix A A ℤ) (a d : ℤ)
    (hc : C.IsSymm) (hn : Nᵀ*N=d•(1 : Matrix I I ℤ) + Sᵀ*C*S)
    (ht : T*N=Q*S) (htt : T*Tᵀ=a•(1 : Matrix A A ℤ))
    (hq : Q*Qᵀ=d•(1 : Matrix A A ℤ) + a•C) (hqc : Q*C=C*Q)
    (p : ℕ) [Fact p.Prime] (u : ℤ) (v h : ℕ)
    (hd : Fintype.card I + Fintype.card A = 2*h)
    (hf : d = (p:ℤ)^(2*v+1)*u) (hu : (u:ZMod p) ≠ 0) :
    IsSquare ((-1 : ZMod p)^h * (-(C.map (Int.castRingHom (ZMod p)))).det) := by
  obtain ⟨X,hx⟩ := block_similarity N S T C Q a d hc hn ht htt hq hqc
  have hs : (aug I C).IsSymm := by
    unfold aug IsSymm
    rw [fromBlocks_transpose,transpose_one,transpose_zero,transpose_zero,transpose_neg,hc.eq]
  have h₀ := odd_multiplier _ X d hs hx p u v h (by rwa [Fintype.card_sum]) hf hu
  let f := Int.castRingHom (ZMod p)
  unfold aug at h₀
  rwa [fromBlocks_map,Matrix.map_one f (map_zero f) (map_one f),Matrix.map_zero f (map_zero f),
    Matrix.map_neg f (map_neg f),det_fromBlocks_zero₁₂,det_one,one_mul] at h₀

end
end MooreArithmetic

