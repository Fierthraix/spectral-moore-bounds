module

public import OddMultiplier
public import ProjectionGram
/-!
# Both determinant tests at arbitrary odd valuation
-/

@[expose] public section
namespace MooreArithmetic
noncomputable section
open Matrix SharpMoore SharpMoore.General

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable (N : Matrix I I ℤ) (S T : Matrix A I ℤ) (C Q : Matrix A A ℤ) (a d : ℤ)

theorem projected
    (hn : Nᵀ*N=d•(1 : Matrix I I ℤ) + Sᵀ*C*S)
    (ht : T*N=Q*S) (htt : T*Tᵀ=a•(1 : Matrix A A ℤ))
    (hq : Qᵀ*Q=d•(1 : Matrix A A ℤ) + a•C)
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (u : ℤ) (v h : ℕ)
    (hd : Fintype.card I + Fintype.card A = 2*h)
    (hf : d = (p:ℤ)^(2*v+1)*u) (hu : (u:ZMod p) ≠ 0) (ha : (a:ZMod p) ≠ 0) :
    IsSquare ((-1 : ZMod p)^h * (-a : ZMod p)^Fintype.card A) := by
  let c := a*(d-1)^2
  let q := a*(d+1)
  let b := 4*a^2
  let J := (1 : Matrix A A ℤ)
  obtain ⟨Z,hz,htz⟩ := projected_gram N S T C Q a d hn ht htt hq
  have hqc : (q • J) * (q • J)ᵀ = (b*d) • J + a • (c • J) := by
    unfold J
    rw [transpose_smul,transpose_one,Matrix.smul_mul,Matrix.one_mul,smul_smul,smul_smul,← add_smul]
    congr 1
    unfold q b c
    ring
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hpp := (Fact.out : Nat.Prime p)
    have hh : ((2:ℕ) : ZMod p) ≠ 0 := by
      rw [ne_eq,ZMod.natCast_eq_zero_iff,Nat.dvd_prime Nat.prime_two]
      exact not_or.mpr ⟨hpp.ne_one,hp⟩
    simpa using hh
  have hb : (↑(b*u):ZMod p) ≠ 0 := by
    unfold b
    push_cast
    rw [show (4:ZMod p)=2^2 by norm_num]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ ha)) hu
  have e : b*d = (p:ℤ)^(2*v+1)*(b*u) := by rw [hf]; ring
  have hs := direct Z S T (c • J) (q • J) a (b*d) (isSymm_one.smul _) hz
    (by rw [Matrix.smul_mul,Matrix.one_mul]; exact htz) htt hqc
    (by rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,
      Matrix.mul_smul,Matrix.one_mul,smul_comm]) p _ _ _ hd e hb
  let f := Int.castRingHom (ZMod p)
  have he : f d = 0 := by rw [hf,map_mul,map_pow]; simp [f]
  have hc : f c = (a:ZMod p) := by
    unfold c
    rw [map_mul,map_pow,map_sub,map_one,he]
    simp [f]
  unfold J at hs
  rwa [Matrix.map_smul' f _ _ (map_mul f),hc,Matrix.map_one f (map_zero f) (map_one f),
    ← neg_smul,det_smul,det_one,mul_one] at hs

end
end MooreArithmetic

