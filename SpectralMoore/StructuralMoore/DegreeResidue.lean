module

public import Semiplane
public import RankLift
public import Augment
public import QuotientDet

/-!
# Modular obstructions at degree 30

Choose whichever of the two orientations has larger stacked rank.
Use the projected form when the group size is a unit, and the direct
form for the two cases where the group size vanishes in the chosen field.
-/

@[expose] public section
namespace SharpMoore
open Matrix

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] {a : ℕ}

theorem Data30.residue_tests (D : Data30 I A a) (p : ℕ) [Fact p.Prime]
    (u : ℤ) (h : ℕ) (hd : Fintype.card I + Fintype.card A = 2*h)
    (hpu : (p:ℤ)*u = 30) (hu : (u:ZMod p) ≠ 0) :
    IsSquare ((-1 : ZMod p)^h * (1-(Fintype.card A : ZMod p))) ∧
    ((a : ZMod p) ≠ 0 → IsSquare ((-1 : ZMod p)^h * (-(a : ZMod p))^Fintype.card A)) := by
  let f := Int.castRingHom (ZMod p)
  have hf : f 30 = 0 := by
    rw [← hpu,map_mul]
    change ((p:ℤ) : ZMod p) * _ = _
    rw [Int.cast_natCast,ZMod.natCast_self,zero_mul]
  have hfa : f (a : ℤ) = (a:ZMod p) := Int.cast_natCast a
  have hr := stack_rank_lift D.N D.S D.T (unity A A - 1) D.Q D.R D.U u hu
    D.S_inv D.T_inv (by rw [hpu,D.gram]) D.align₂
  obtain ⟨E,hw⟩ : ∃ E : Data30 I A a, h ≤ (fromRows (E.N.map f) (E.S.map f)).rank := by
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

theorem residue_excludes (D : Data30 I A a)
    (hi : Fintype.card I = 870+a) (hb : Fintype.card A * a = 870+a)
    (ha : a = 3 ∨ a = 5 ∨ a = 15 ∨ a = 29 ∨ a = 30) : False := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rcases ha with rfl|rfl|rfl|rfl|rfl
  · have ht := (D.residue_tests 5 6 582 (by omega) (by decide) (by decide)).2 (by decide)
    rw [show Fintype.card A = 291 by omega] at ht
    exact (by decide : ¬IsSquare ((-1 : ZMod 5)^582 * (-(↑(3:ℕ) : ZMod 5))^291)) ht
  · have ht := (D.residue_tests 3 10 525 (by omega) (by decide) (by decide)).2 (by decide)
    rw [show Fintype.card A = 175 by omega] at ht
    exact (by decide : ¬IsSquare ((-1 : ZMod 3)^525 * (-(↑(5:ℕ) : ZMod 3))^175)) ht
  · have ht := (D.residue_tests 3 10 472 (by omega) (by decide) (by decide)).1
    rw [show Fintype.card A = 59 by omega] at ht
    exact (by decide : ¬IsSquare ((-1 : ZMod 3)^472 * (1-(↑(59:ℕ) : ZMod 3)))) ht
  · have ht := (D.residue_tests 3 10 465 (by omega) (by decide) (by decide)).2 (by decide)
    rw [show Fintype.card A = 31 by omega] at ht
    exact (by decide : ¬IsSquare ((-1 : ZMod 3)^465 * (-(↑(29:ℕ) : ZMod 3))^31)) ht
  · have ht := (D.residue_tests 3 10 465 (by omega) (by decide) (by decide)).1
    rw [show Fintype.card A = 30 by omega] at ht
    exact (by decide : ¬IsSquare ((-1 : ZMod 3)^465 * (1-(↑(30:ℕ) : ZMod 3)))) ht

end SharpMoore
