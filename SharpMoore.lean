module

public import SharpTwins

/-!
# The sharp upper bound in the spectral Moore problem at √k
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {s : ℝ}
variable (h : Setup G d s)
include h

theorem count_final : Fintype.card V ≤ 2*d^2 := by
  by_contra! hn
  let x := Classical.arbitrary V
  have h1 := odd_count h (Or.inl hn.le) x
  have h2 := twin_count h x
  have h3 := shell_size h x
  have h4 : Fintype.card V ≤
      (twins G x).card + ((shell G x).card + (oddSet G x).card) := by
    rw [← card_compl_add_card (shell G x ∪ oddSet G x)]
    exact Nat.add_le_add_left (card_union_le _ _) _
  have h5 : 0 < d-1 := by have := h.degree; omega
  have h6 := Nat.mul_lt_mul_of_pos_left hn h5
  have h7 : d-1+1=d := by omega
  have e : (d-1)*Fintype.card V + Fintype.card V = d*Fintype.card V := by
    simpa only [Nat.add_mul,Nat.one_mul] using congrArg (· * Fintype.card V) h7
  have e' : (d-1)*(2*d^2) + 2*d^2 = d*(2*d^2) := by
    rw [← Nat.succ_mul,show (d-1).succ=d by omega]
  linarith only [h6,e,e',h2,Nat.mul_le_mul_left d h4,Nat.mul_le_mul_left (d+1) h1,
    congrArg (· * d) h3]

omit h [DecidableEq V] in
theorem square_root_order (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hd : 9 ≤ d) (hg : G.IsRegularOfDegree d)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt d)) :
    Fintype.card V ≤ 2*d^2 := by
  by_cases hn : Fintype.card V ≤ 2*d^2
  · exact hn
  have he : 2*(d:ℝ)*((d:ℝ)-1) < Fintype.card V := by
    have hh : 2*(d:ℝ)^2 < Fintype.card V := by exact_mod_cast (lt_of_not_ge hn)
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hp : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
  classical
  exact count_final (G := G) (s := Real.sqrt d)
    ⟨hg,hs,he,hd,Real.sq_sqrt (by positivity),hp⟩

end
end SharpMoore
