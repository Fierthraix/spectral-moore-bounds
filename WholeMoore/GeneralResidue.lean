module

public import GeneralIncidence
public import RankLift
public import Augment
public import GeneralDet
public import ExtraDet
public import GeneralQuotientStack
public import TestsOnly

/-!
# Modular obstructions

Choose whichever of the two orientations has larger stacked rank.
Use the projected form when the group size is a unit, and the direct
form for cases where the group size vanishes in the chosen field.
-/

@[expose] public section
namespace SharpMoore.General
open Matrix

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] {k a : ℕ}

theorem Incidence.residue_tests (D : Incidence I A k a) (p : ℕ) [Fact p.Prime]
    (u : ℤ) (h : ℕ) (hd : Fintype.card I + Fintype.card A = 2*h)
    (hpu : (p:ℤ)*u = k) (hu : (u:ZMod p) ≠ 0) :
    IsSquare ((-1 : ZMod p)^h * (1-(Fintype.card A : ZMod p))) ∧
    ((a : ZMod p) ≠ 0 → IsSquare ((-1 : ZMod p)^h * (-(a : ZMod p))^Fintype.card A)) := by
  let f := Int.castRingHom (ZMod p)
  have hf : f (k:ℤ) = 0 := by
    rw [← hpu,map_mul]
    change ((p:ℤ) : ZMod p) * _ = _
    rw [Int.cast_natCast,ZMod.natCast_self,zero_mul]
  have hfa : f (a : ℤ) = (a:ZMod p) := Int.cast_natCast a
  have hr := stack_rank_lift D.N D.S D.T (unity A A - 1) D.Q D.R D.U u hu
    D.S_inv D.T_inv (by rw [hpu,D.gram]) D.align₂
  obtain ⟨E,hw⟩ : ∃ E : Incidence I A k a, h ≤ (fromRows (E.N.map f) (E.S.map f)).rank := by
    by_cases hh : h ≤ (fromRows (D.N.map f) (D.S.map f)).rank
    · exact ⟨D,hh⟩
    refine ⟨D.swap,?_⟩
    change h ≤ (fromRows (D.Nᵀ.map f) (D.T.map f)).rank
    unfold f at *
    omega
  let C : Matrix A A (ZMod p) := (unity A A - 1).map f
  have hn : (E.N.map f)ᵀ * E.N.map f = (E.S.map f)ᵀ * C * E.S.map f := by
    rw [← transpose_map,← Matrix.map_mul,E.gram,Matrix.map_add f (map_add f),
      Matrix.map_smul' f _ _ (map_mul f),hf,zero_smul,zero_add,Matrix.map_mul,
      Matrix.map_mul,transpose_map]
  constructor
  · have hc : C.IsSymm := by
      unfold C IsSymm
      rw [← transpose_map,transpose_sub,transpose_one]
      rfl
    have hd' : -C = 1 - Matrix.of (fun (_ _ : A) => (1:ZMod p)) := by
      unfold C
      rw [Matrix.map_sub f (map_sub f),Matrix.map_one f (map_zero f) (map_one f),neg_sub]
      have he : (unity A A).map f = Matrix.of (fun (_ _ : A) => (1:ZMod p)) := by
        ext i j
        exact map_one f
      rw [he]
    have ht := stacked_square (E.N.map f) (E.S.map f) C h hd hw hn hc
    rwa [hd',det_ones_sub] at ht
  · intro ha
    apply projected_square (E.N.map f) (E.S.map f) (E.T.map f) (E.Q.map f) C
      (a:ZMod p) h hd hw hn _ _ _ ha
    · rw [← Matrix.map_mul,E.align₂,Matrix.map_mul]
    · rw [← transpose_map,← Matrix.map_mul,E.cols,Matrix.map_smul' f _ _ (map_mul f),
        hfa,Matrix.map_one f (map_zero f) (map_one f)]
    · rw [← transpose_map,← Matrix.map_mul,E.quotient,Matrix.map_add f (map_add f),
        Matrix.map_smul' f _ _ (map_mul f),hf,zero_smul,zero_add,
        Matrix.map_smul' f _ _ (map_mul f),hfa]


/-- Package the modular tests for the class incidence data. -/
theorem Incidence.tests (D : Incidence I A k a) (hk : 1 ≤ k) (hp : 0 < a)
    (hi : Fintype.card I = k*(k-1)+a)
    (ha : 1 < Fintype.card A) (hb : Fintype.card A * a = k*(k-1)+a) :
    Tests k a (Fintype.card A) := by
  constructor
  · intro p _ u h hd hpu hu
    exact D.residue_tests p u h (by rw [hi,hd]) hpu hu
  · intro p _
    exact D.quotient_square (ZMod p) hk ha hb
  · have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
    exact D.quotient_stack hp
  · intro p _ hn
    exact D.incidence_square (ZMod p) hk ha hb hi hp hn
  · exact D.incidence_square ℚ hk ha hb hi hp (by positivity)
  · exact D.quotient_square ℚ hk ha hb

end SharpMoore.General
