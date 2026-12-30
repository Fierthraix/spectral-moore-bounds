module

public import GeneralIncidence
public import RankLift
public import Augment
public import Mathlib.FieldTheory.Finite.Basic

/-!
# A second rank lift on the quotient

For the quotient Q, the single group sum is the all-ones row. The identities for
Q and its transpose imply that all row and column sums agree. This permits
a second use of the lifting argument at primes exactly dividing k-a.
-/

@[expose] public section
namespace SharpMoore.General
open Matrix

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
variable {k a : ℕ} (D : Incidence I A k a)

theorem Incidence.swap_quotient : D.swap.Q = D.Qᵀ := by
  have e := congrArg Matrix.transpose D.align₁
  simp only [transpose_mul,transpose_transpose] at e
  change D.S * D.Nᵀ * D.U = D.Qᵀ
  rw [e,Matrix.mul_assoc,D.T_inv,Matrix.mul_one]

theorem Incidence.quotient_gram :
    D.Qᵀ * D.Q = ((k:ℤ)-a) • (1 : Matrix A A ℤ) + (a:ℤ) • unity A A := by
  rw [D.quotient,sub_smul,smul_sub]
  abel

theorem Incidence.quotient_commutes (ha : 0 < a) : D.Q * unity A A = unity A A * D.Q := by
  have e := D.swap.quotient_gram
  rw [D.swap_quotient,transpose_transpose] at e
  have he : D.Q * (D.Qᵀ * D.Q) = D.Q * D.Qᵀ * D.Q := (Matrix.mul_assoc _ _ _).symm
  rw [e,D.quotient_gram,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,
    Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul] at he
  have h := add_left_cancel he
  ext i j
  exact mul_left_cancel₀ (show (a:ℤ) ≠ 0 by positivity) (congrArg (fun M => M i j) h)

theorem Incidence.quotient_total [Nonempty A] (ha : 0 < a) :
    ∃ s : ℤ, unity Unit A * D.Q = s • unity Unit A ∧
      s*s = ((k:ℤ)-a) + a * (Fintype.card A:ℤ) := by
  let x := Classical.arbitrary A
  let s : ℤ := ∑ j, D.Q x j
  have he (i j : A) : ∑ t, D.Q i t = ∑ t, D.Q t j := by
    simpa [Matrix.mul_apply,unity] using congrArg (fun M => M i j) (D.quotient_commutes ha)
  have h₁ : unity Unit A * D.Q = s • unity Unit A := by
    ext i j
    simpa [Matrix.mul_apply,unity,s] using (he x j).symm
  have h₂ : unity Unit A * D.Qᵀ = s • unity Unit A := by
    ext i j
    simpa [Matrix.mul_apply,unity,s] using (he j x).trans (he x x).symm
  have hg : unity Unit A * (D.Qᵀ * D.Q) = (s*s) • unity Unit A := by
    rw [← Matrix.mul_assoc,h₂,Matrix.smul_mul,h₁,smul_smul]
  rw [D.quotient_gram,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul] at hg
  refine ⟨s,h₁,?_⟩
  simpa [unity,Matrix.mul_apply] using congrArg (fun M => M () x) hg.symm

theorem Incidence.stack_gram :
    D.Qᵀ * D.Q = ((k:ℤ)-a) • (1 : Matrix A A ℤ) +
      (unity Unit A)ᵀ * ((a:ℤ) • (1 : Matrix Unit Unit ℤ)) * unity Unit A := by
  have h : (unity Unit A)ᵀ * unity Unit A = unity A A := by
    ext i j
    simp [Matrix.mul_apply,unity]
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,h,D.quotient_gram]

include D in
theorem Incidence.quotient_choose [Nonempty A] (ha : 0 < a)
    (p : ℕ) [Fact p.Prime] (u : ℤ) (h : ℕ)
    (hd : Fintype.card A + 1 = 2*h) (hpu : (p:ℤ)*u = (k:ℤ)-a) (hu : (u:ZMod p) ≠ 0) :
    ∃ E : Incidence I A k a,
      h ≤ (fromRows (E.Q.map (Int.castRingHom (ZMod p)))
        ((unity Unit A).map (Int.castRingHom (ZMod p)))).rank := by
  let f := Int.castRingHom (ZMod p)
  obtain ⟨s,hs,_⟩ := D.quotient_total ha
  obtain ⟨R,hr⟩ := slots_right (fun _ : A => ())
    (fun _ => ⟨Classical.arbitrary A,rfl⟩)
  have hr' : unity Unit A * R = 1 := by simpa [slots,unity] using hr
  have hrank := stack_rank_lift D.Q (unity Unit A) (unity Unit A)
    ((a:ℤ) • (1 : Matrix Unit Unit ℤ)) (s • (1 : Matrix Unit Unit ℤ)) R R u hu hr' hr'
    (by rw [hpu,D.stack_gram]) (by rw [Matrix.smul_mul,Matrix.one_mul,hs])
  rw [Fintype.card_unit,hd] at hrank
  by_cases hh : h ≤ (fromRows (D.Q.map f) ((unity Unit A).map f)).rank
  · exact ⟨D,hh⟩
  refine ⟨D.swap,?_⟩
  rw [D.swap_quotient]
  unfold f at hh
  omega

include D in
theorem Incidence.quotient_stack [Nonempty A] (ha : 0 < a)
    (p : ℕ) [Fact p.Prime] (u : ℤ) (h : ℕ)
    (hd : Fintype.card A + 1 = 2*h) (hpu : (p:ℤ)*u = (k:ℤ)-a) (hu : (u:ZMod p) ≠ 0) :
    IsSquare ((-1:ZMod p)^h * (-(a:ZMod p))) ∧
    IsSquare ((-1:ZMod p)^h * (-(Fintype.card A:ZMod p))) := by
  let f := Int.castRingHom (ZMod p)
  let S := (unity Unit A).map f
  let C := (a:ZMod p) • (1 : Matrix Unit Unit (ZMod p))
  obtain ⟨E,hw⟩ := D.quotient_choose ha p u h hd hpu hu
  have hd' : Fintype.card A + Fintype.card Unit = 2*h := by rwa [Fintype.card_unit]
  have hf : f ((k:ℤ)-a) = 0 := by
    rw [← hpu,map_mul]
    change ((p:ℤ) : ZMod p) * _ = _
    rw [Int.cast_natCast,ZMod.natCast_self,zero_mul]
  have hfa : f (a:ℤ) = (a:ZMod p) := Int.cast_natCast _
  have hn : (E.Q.map f)ᵀ * E.Q.map f = Sᵀ * C * S := by
    unfold S C
    rw [← transpose_map,← Matrix.map_mul,E.stack_gram,Matrix.map_add f (map_add f),
      Matrix.map_smul' f _ _ (map_mul f),hf,zero_smul,zero_add,Matrix.map_mul,
      Matrix.map_mul,transpose_map,Matrix.map_smul' f _ _ (map_mul f),hfa,
      Matrix.map_one f (map_zero f) (map_one f)]
  constructor
  · have ht := stacked_square (E.Q.map f) S C h hd' hw hn (isSymm_one.smul _)
    unfold C at ht
    rwa [← neg_smul,det_smul,det_one,mul_one,Fintype.card_unit,pow_one] at ht
  · by_cases hb : (Fintype.card A:ZMod p) = 0
    · rw [hb,neg_zero,mul_zero]
      exact ⟨0,by simp⟩
    obtain ⟨s,hs,hsq⟩ := E.quotient_total ha
    let Q := f s • (1 : Matrix Unit Unit (ZMod p))
    have ht : S * E.Q.map f = Q * S := by
      unfold S Q
      rw [← Matrix.map_mul,hs,Matrix.map_smul' f _ _ (map_mul f),
        Matrix.smul_mul,Matrix.one_mul]
    have htt : S * Sᵀ = (Fintype.card A:ZMod p) • (1 : Matrix Unit Unit (ZMod p)) := by
      ext i j
      simp [Matrix.mul_apply,S,unity,f]
    have hqq : Qᵀ * Q = (Fintype.card A:ZMod p) • C := by
      have hfs := congrArg f hsq
      have hfb : f (Fintype.card A:ℤ) = (Fintype.card A:ZMod p) := Int.cast_natCast _
      rw [map_mul,map_add,hf,zero_add,map_mul,hfa,hfb,mul_comm (a:ZMod p)] at hfs
      unfold Q C
      rw [transpose_smul,transpose_one,Matrix.smul_mul,Matrix.one_mul,
        smul_smul,hfs,smul_smul]
    have ht' := projected_square (E.Q.map f) S S Q C (Fintype.card A:ZMod p) h
      hd' hw hn ht htt hqq hb
    rwa [Fintype.card_unit,pow_one] at ht'

end SharpMoore.General
