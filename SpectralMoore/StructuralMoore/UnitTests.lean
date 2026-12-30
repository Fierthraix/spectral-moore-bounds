module

public import SingularI
public import StrongTests

/-!
# A graph criterion using units after removing arbitrary powers of p

For p dividing the multiplier to odd order, the class size supplies a unit
after its own p-part is removed. The parity of that part selects the
signed determinant. All tests are simultaneous necessary conditions.
-/

@[expose] public section
namespace MooreArithmetic
open SharpMoore SharpMoore.General SimpleGraph MooreGap ProjectiveMoore

structure UnitTests (k a b : ℕ) : Prop extends Strong k a b where
  incOdd (p : ℕ) [Fact p.Prime] (x y : ℤ) (i j h : ℕ)
      (hd : k*(k-1)+a+b = 2*h) (hx : (k:ℤ) = (p:ℤ)^(2*i+1)*x)
      (hy : (a:ℤ) = (p:ℤ)^(2*j+1)*y) (hu : (x:ZMod p) ≠ 0) :
      IsSquare ((-1:ZMod p)^h * ((x:ZMod p)*(y:ZMod p))^b)
  incEven (p : ℕ) [Fact p.Prime] (x y : ℤ) (i j h : ℕ)
      (hd : k*(k-1)+a+b = 2*h) (hx : (k:ℤ) = (p:ℤ)^(2*i+1)*x)
      (hy : (a:ℤ) = (p:ℤ)^(2*j)*y) (hu : (x:ZMod p) ≠ 0) :
      IsSquare ((-1:ZMod p)^h * (-(y:ZMod p))^b)
  quotOdd (ha : a < k) (p : ℕ) [Fact p.Prime] (x y : ℤ) (i j h : ℕ)
      (hd : b+1 = 2*h) (hx : (k:ℤ)-a = (p:ℤ)^(2*i+1)*x)
      (hy : (a:ℤ) = (p:ℤ)^(2*j+1)*y) (hu : (x:ZMod p) ≠ 0) :
      IsSquare ((-1:ZMod p)^h * ((x:ZMod p)*(y:ZMod p)))
  quotEven (p : ℕ) [Fact p.Prime] (x y : ℤ) (i j h : ℕ)
      (hd : b+1 = 2*h) (hx : (k:ℤ)-a = (p:ℤ)^(2*i+1)*x)
      (hy : (a:ℤ) = (p:ℤ)^(2*j)*y) (hu : (x:ZMod p) ≠ 0) :
      IsSquare ((-1:ZMod p)^h * (-(y:ZMod p)))

variable {k a : ℕ}

theorem unit_tests {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (D : Incidence I A k a) (hk : 1 ≤ k) (ha : 0 < a)
    (hi : Fintype.card I = k*(k-1)+a) (hA : 1 < Fintype.card A)
    (hb : Fintype.card A * a = k*(k-1)+a) : UnitTests k a (Fintype.card A) := by
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  exact ⟨strong_tests D hk ha hi hA hb,
    fun p _ x y i j h hd => singular_incidence D ha p x y i j h (by rwa [hi]),
    fun p _ x y i j h hd => even_incidence D ha p x y i j h (by rwa [hi]),
    singular_quotient D ha, even_quotient D ha⟩

/-- The full set of necessary conditions for any graph above the
projective-plane order at the square-root cutoff. -/
theorem unit_large {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hk : 17 ≤ k) (hg : G.IsRegularOfDegree k)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt k))
    (hn : 2*(k*(k-1)+1) < Fintype.card V) :
    ∃ a : ℕ, 1 < a ∧ a ≤ k ∧ a ∣ k*(k-1) ∧
      Fintype.card V = 2*(k*(k-1)+a) ∧ UnitTests k a (k*(k-1)/a+1) := by
  classical
  have he : 2*(k:ℝ)*((k:ℝ)-1) < Fintype.card V := by
    rw [mul_assoc, ← Nat.cast_one (R := ℝ), ← Nat.cast_sub (by omega : 1 ≤ k)]
    exact_mod_cast (by omega : 2*(k*(k-1)) < Fintype.card V)
  have hp : 0 < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < k by omega))
  have h : Setup G k (Real.sqrt k) := ⟨hg, hs, he, by omega, Real.sq_sqrt (by positivity), hp⟩
  let x := Classical.arbitrary V
  obtain ⟨a, ha, hu, hd, hv, ht⟩ := defect h (Or.inr hk) x
  refine ⟨a, by omega, hu, hd, hv, ?_⟩
  let b := k*(k-1)/a+1
  have hb : b*a = k*(k-1)+a := by
    unfold b
    rw [Nat.add_mul, Nat.div_mul_cancel hd, one_mul]
  have hb' : 1 < b := by
    have hn' : 0 < k*(k-1) := Nat.mul_pos (by omega) (by omega)
    by_contra! hle
    have := Nat.mul_le_mul_right a hle
    rw [one_mul] at this
    omega
  obtain ⟨D⟩ := configuration h (Or.inr hk) x ha ht hv hb
  have ht' := unit_tests D (by omega) ha (Fintype.card_fin _)
    (by rw [Fintype.card_fin]; exact hb') (by rw [Fintype.card_fin]; exact hb)
  rwa [Fintype.card_fin] at ht'

/-- The finite-field lower construction and exhaustive arithmetic exclusion
give the sharp order on the entire closed interval. -/
theorem unit_plateau (hk : 17 ≤ k) (hp : IsPrimePow (k-1))
    (hx : ∀ a : ℕ, 1 < a → a ≤ k → a ∣ k*(k-1) → ¬ UnitTests k a (k*(k-1)/a+1)) :
    Plateau k := by
  intro b hl hu
  constructor
  · have he : k-1+1 = k := by omega
    have hs : Real.sqrt (↑(k-1:ℕ)) ≤ b := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      exact hl
    have hm := projective_power hp hs
    rw [he, show (k-1)^2+(k-1)+1 = k*(k-1)+1 by
      nlinarith [congrArg (· * (k-1)) he]] at hm
    exact hm
  · rintro n ⟨V,hv,G,he,hc,hg,hs,rfl⟩
    have := hc.nonempty
    by_contra! hn
    obtain ⟨a, ha, hka, hd, _, D⟩ := unit_large G hk hg
      (fun v t hv hz ev => (hs v t hv hz ev).trans hu) hn
    exact hx a ha hka hd D

end MooreArithmetic
