module

public import Projected
public import Certify
/-!
# Odd-valuation necessary conditions for every large spectral Moore graph
-/

@[expose] public section
namespace MooreArithmetic
noncomputable section
open Matrix SharpMoore SharpMoore.General


/-- Exact odd valuation at p, with the unit allowed to have either sign. -/
def OddFactor (p : ℕ) (d : ℤ) := ∃ (u : ℤ) (v : ℕ), d = (p:ℤ)^(2*v+1)*u ∧ (u:ZMod p) ≠ 0

theorem nat_factor {p u v d : ℕ} (hf : d = p^(2*v+1)*u) (hu : ¬p ∣ u) :
    OddFactor p d := by
  refine ⟨u,v,by exact_mod_cast hf,?_⟩
  rwa [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff]

structure Strong (k a b : ℕ) : Prop extends Tests k a b where
  full (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h : ℕ)
      (hd : k*(k-1)+a+b=2*h) (hf : OddFactor p k) :
      IsSquare ((-1:ZMod p)^h * (1-(b:ZMod p))) ∧
        ((a:ZMod p) ≠ 0 → IsSquare ((-1:ZMod p)^h * (-(a:ZMod p))^b))
  reduced (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (h : ℕ)
      (hd : b+1=2*h) (hf : OddFactor p ((k:ℤ)-a)) :
      IsSquare ((-1:ZMod p)^h * (-(a:ZMod p))) ∧
        IsSquare ((-1:ZMod p)^h * (-(b:ZMod p)))

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {k a b : ℕ} (D : Incidence I A k a)
include D

theorem full_test (ha : 0 < a) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (h : ℕ) (hd : Fintype.card I + Fintype.card A = 2*h) (hf : OddFactor p k) :
    IsSquare ((-1:ZMod p)^h * (1-(Fintype.card A:ZMod p))) ∧
      ((a:ZMod p) ≠ 0 → IsSquare ((-1:ZMod p)^h * (-(a:ZMod p))^Fintype.card A)) := by
  let C := unity A A - 1
  obtain ⟨u,v,hf,hu⟩ := hf
  have hc : C.IsSymm := by unfold C IsSymm; rw [transpose_sub,transpose_one]; rfl
  have hq := D.swap.quotient
  rw [D.swap_quotient,transpose_transpose] at hq
  have ht : D.Q*C=C*D.Q := by
    unfold C
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,D.quotient_commutes ha]
  constructor
  · have hs := direct D.N D.S D.T C D.Q a k hc D.gram D.align₂ D.cols hq ht p u v h hd hf hu
    let f := Int.castRingHom (ZMod p)
    have he : (unity A A).map f = Matrix.of (fun (_ _ : A) => (1:ZMod p)) := by
      ext i j
      exact map_one f
    unfold C at hs
    rwa [Matrix.map_sub f (map_sub f),Matrix.map_one f (map_zero f) (map_one f),
      he,neg_sub,General.det_ones_sub] at hs
  · intro hn
    simpa only [Int.cast_natCast] using projected D.N D.S D.T C D.Q a k D.gram D.align₂ D.cols D.quotient
      p hp u v h hd hf hu (by rwa [Int.cast_natCast])

theorem reduced_test [Nonempty A] (ha : 0 < a) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (h : ℕ) (hd : Fintype.card A + 1 = 2*h) (hf : OddFactor p ((k:ℤ)-a)) :
    IsSquare ((-1:ZMod p)^h * (-(a:ZMod p))) ∧
      IsSquare ((-1:ZMod p)^h * (-(Fintype.card A:ZMod p))) := by
  obtain ⟨u,v,hf,hu⟩ := hf
  obtain ⟨s,hs,he⟩ := D.quotient_total ha
  let S := unity Unit A
  let J := (1 : Matrix Unit Unit ℤ)
  have ht : S*D.Q = (s • J)*S := by rw [Matrix.smul_mul,Matrix.one_mul]; exact hs
  have htt : S*Sᵀ = (Fintype.card A : ℤ) • J := by
    ext i j
    simp [Matrix.mul_apply,S,J,unity]
  have hq : (s • J)*(s • J)ᵀ = ((k:ℤ)-a) • J + (Fintype.card A:ℤ) • ((a:ℤ) • J) := by
    unfold J
    rw [transpose_smul,transpose_one,Matrix.smul_mul,Matrix.one_mul,smul_smul,he,
      smul_smul,mul_comm (a:ℤ),add_smul]
  have hc : (s • J)*((a:ℤ) • J) = ((a:ℤ) • J)*(s • J) := by
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_comm s (a:ℤ)]
  have hd' : Fintype.card A + Fintype.card Unit = 2*h := by rwa [Fintype.card_unit]
  constructor
  · have h₀ := direct D.Q S S ((a:ℤ) • J) (s • J) (Fintype.card A) ((k:ℤ)-a)
      (isSymm_one.smul _) D.stack_gram ht htt hq hc p u v h hd' hf hu
    let f := Int.castRingHom (ZMod p)
    unfold J at h₀
    have ha' : f a = (a:ZMod p) := Int.cast_natCast _
    rwa [Matrix.map_smul' f _ _ (map_mul f),ha',Matrix.map_one f (map_zero f) (map_one f),
      ← neg_smul,det_smul,det_one,mul_one,Fintype.card_unit,pow_one] at h₀
  · by_cases hb : (Fintype.card A : ZMod p) = 0
    · rw [hb,neg_zero,mul_zero]
      exact ⟨0,by simp⟩
    have hq' : (s • J)ᵀ*(s • J) = ((k:ℤ)-a) • J + (Fintype.card A:ℤ) • ((a:ℤ) • J) := by
      simpa only [J,transpose_smul,transpose_one] using hq
    have h₀ := projected D.Q S S ((a:ℤ) • J) (s • J) (Fintype.card A) ((k:ℤ)-a)
      D.stack_gram ht htt hq' p hp u v h hd' hf hu (by rwa [Int.cast_natCast])
    rwa [Fintype.card_unit,pow_one,Int.cast_natCast] at h₀

theorem strong_tests (hk : 1 ≤ k) (ha : 0 < a)
    (hi : Fintype.card I = k*(k-1)+a)
    (hA : 1 < Fintype.card A) (hb : Fintype.card A * a = k*(k-1)+a) :
    Strong k a (Fintype.card A) := by
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  exact ⟨D.tests hk ha hi hA hb, fun p _ hp h hd =>
    full_test D ha p hp h (by rwa [hi]), reduced_test D ha⟩

omit D

open SimpleGraph MooreGap
variable {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
  [DecidableRel G.Adj]

/-- The arithmetic tests apply also at equality and, for 9 ≤ k < 17, at
orders at least 2k². -/
theorem strong_near (hk : 9 ≤ k) (hh : 2*k^2 ≤ Fintype.card V ∨ 17 ≤ k)
    (hg : G.IsRegularOfDegree k) (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt k))
    (hn : 2*(k*(k-1)) < Fintype.card V) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ k ∧ a ∣ k*(k-1) ∧
      Fintype.card V = 2*(k*(k-1)+a) ∧ Strong k a (k*(k-1)/a+1) := by
  classical
  have he : 2*(k:ℝ)*((k:ℝ)-1) < Fintype.card V := by
    rw [mul_assoc,← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ k)]
    exact_mod_cast hn
  have hp : 0 < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < k by omega))
  have h : Setup G k (Real.sqrt k) := ⟨hg,hs,he,hk,Real.sq_sqrt (by positivity),hp⟩
  let x := Classical.arbitrary V
  obtain ⟨a,ha,hu,hd,hv,ht⟩ := defect h hh x
  refine ⟨a,ha,hu,hd,hv,?_⟩
  let b := k*(k-1)/a+1
  have hb : b*a = k*(k-1)+a := by
    unfold b
    rw [Nat.add_mul,Nat.div_mul_cancel hd,one_mul]
  have hb' : 1 < b := by
    have hn' : 0 < k*(k-1) := Nat.mul_pos (by omega) (by omega)
    by_contra! hle
    have := Nat.mul_le_mul_right a hle
    rw [one_mul] at this
    omega
  obtain ⟨D⟩ := configuration h hh x ha ht hv hb
  have ht' := strong_tests D (by omega) ha (Fintype.card_fin _) (by rw [Fintype.card_fin]; exact hb')
    (by rw [Fintype.card_fin]; exact hb)
  rwa [Fintype.card_fin] at ht'


theorem strong_large (hk : 17 ≤ k) (hg : G.IsRegularOfDegree k)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt k))
    (hn : 2*(k*(k-1)+1) < Fintype.card V) :
    ∃ a : ℕ, 1 < a ∧ a ≤ k ∧ a ∣ k*(k-1) ∧
      Fintype.card V = 2*(k*(k-1)+a) ∧ Strong k a (k*(k-1)/a+1) := by
  obtain ⟨a,_,hu,hd,hv,ht⟩ := strong_near G (by omega) (Or.inr hk) hg hs (by omega)
  exact ⟨a,by omega,hu,hd,hv,ht⟩

end
end MooreArithmetic

