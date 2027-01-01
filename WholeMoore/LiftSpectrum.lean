module

public import Parallel

/-! From a square incidence structure with point classes to a graph witness. -/

@[expose] public section
noncomputable section

namespace MooreGeometry

open Finset SimpleGraph SharpMoore MooreGap ProjectiveMoore Matrix Sum

variable {I J A : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq A]

/-- Incidence entries for any two sorts. -/
def entry (R : I → J → Prop) [∀ i j, Decidable (R i j)] (i : I) (j : J) : ℝ :=
  if R i j then 1 else 0

/-- Bipartite incidence graph. -/
def liftGraph (R : I → J → Prop) : SimpleGraph (I ⊕ J) where
  Adj a b := match a, b with
    | inl i, inr j => R i j
    | inr j, inl i => R i j
    | _, _ => False
  symm := by constructor; rintro (i|j) (i'|j') <;> simp
  loopless := by constructor; rintro (i|j) <;> simp

/-- The point-pair counts needed by the converse. -/
structure LiftData (R : I → J → Prop) [∀ i j, Decidable (R i j)] (c : I → A) (k : ℕ) : Prop where
  pos : 0 < k
  rows : ∀ i, ∑ j, entry R i j = k
  cols : ∀ j, ∑ i, entry R i j = k
  overlap : ∀ i t, (∑ j, entry R i j * entry R t j) =
    (if i = t then (k : ℝ) else 0) + 1 - (if c i = c t then 1 else 0)
  other : ∀ i, ∃ t, c i ≠ c t

namespace LiftData

variable {R : I → J → Prop} [∀ i j, Decidable (R i j)] {c : I → A} {k : ℕ}

local instance decLift : DecidableRel (liftGraph R).Adj
  | inl i, inr j => inferInstanceAs (Decidable (R i j))
  | inr j, inl i => inferInstanceAs (Decidable (R i j))
  | inl _, inl _ => isFalse id
  | inr _, inr _ => isFalse id

omit [DecidableEq I] [DecidableEq A] in
private theorem left (v : I ⊕ J → ℝ) (i : I) :
    ((liftGraph R).adjMatrix ℝ *ᵥ v) (inl i) = ∑ j, entry R i j * v (inr j) := by
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,adjMatrix_apply,entry]
  change (∑ t : I, 0 * v (inl t)) + (∑ j, entry R i j * v (inr j)) = _
  simp only [zero_mul, sum_const_zero, zero_add]
  rfl

omit [DecidableEq I] [DecidableEq A] in
private theorem right (v : I ⊕ J → ℝ) (j : J) :
    ((liftGraph R).adjMatrix ℝ *ᵥ v) (inr j) = ∑ i, entry R i j * v (inl i) := by
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,adjMatrix_apply,entry]
  change (∑ i, entry R i j * v (inl i)) + (∑ t : J, 0 * v (inr t)) = _
  simp only [zero_mul, sum_const_zero, add_zero]
  rfl

variable (D : LiftData R c k)
include D

private theorem regular : (liftGraph R).IsRegularOfDegree k := by
  rintro (i|j)
  · have h := left (R := R) (fun _ => 1) i
    simp only [adjMatrix_mulVec_apply, sum_const, nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree,
      D.rows, Nat.cast_inj] at h
    exact h
  · have h := right (R := R) (fun _ => 1) j
    simp only [adjMatrix_mulVec_apply, sum_const, nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree,
      D.cols, Nat.cast_inj] at h
    exact h

private theorem across {i t : I} (h : c i ≠ c t) :
    (liftGraph R).Reachable (inl i) (inl t) := by
  have hex : ∃ j, R i j ∧ R t j := by
    by_contra! hn
    have hz : ∀ j, entry R i j * entry R t j = 0 := by
      intro j
      by_cases hi : R i j
      · simp [entry, hn j hi]
      · simp [entry, hi]
    have e := D.overlap i t
    have hit : i ≠ t := fun e => h (congrArg c e)
    simp [hz, hit, h] at e
  obtain ⟨j,hij,htj⟩ := hex
  exact (show (liftGraph R).Adj (inl i) (inr j) from hij).reachable.trans
    (show (liftGraph R).Adj (inr j) (inl t) from htj).reachable

private theorem connected [Nonempty I] : (liftGraph R).Connected := by
  let i := Classical.arbitrary I
  have hreach (t : I) : (liftGraph R).Reachable (inl i) (inl t) := by
    by_cases h : c i = c t
    · obtain ⟨u,hu⟩ := D.other i
      exact (D.across hu).trans (D.across (show c u ≠ c t by rw [← h]; exact hu.symm))
    · exact D.across h
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨inl i, ?_⟩
  rintro (t|j)
  · exact hreach t
  · have hex : ∃ t, R t j := by
      by_contra! hn
      have hz := D.cols j
      simp [entry,hn] at hz
      exact (by exact_mod_cast D.pos.ne' : (k : ℝ) ≠ 0) (by simpa using hz.symm)
    obtain ⟨t,ht⟩ := hex
    exact (hreach t).trans (show (liftGraph R).Adj (inl t) (inr j) from ht).reachable

private theorem card : Fintype.card (I ⊕ J) = 2 * Fintype.card I := by
  have h : (Fintype.card I : ℝ) * k = Fintype.card J * (k : ℝ) := by
    have hsum : (∑ i, ∑ j, entry R i j) = ∑ j, ∑ i, entry R i j := sum_comm
    simpa only [D.rows,D.cols,sum_const,card_univ,nsmul_eq_mul] using hsum
  have he : Fintype.card I = Fintype.card J := by
    exact_mod_cast mul_right_cancel₀ (by exact_mod_cast D.pos.ne' : (k : ℝ) ≠ 0) h
  rw [Fintype.card_sum, he, two_mul]

private theorem square (v : I ⊕ J → ℝ) (b : ℝ)
    (he : (liftGraph R).adjMatrix ℝ *ᵥ v = b • v) (i : I) :
    b ^ 2 * v (inl i) = (k : ℝ) * v (inl i) + (∑ t : I, v (inl t)) -
      ∑ t : I, if c i = c t then v (inl t) else 0 := by
  have hl (x : I) : b * v (inl x) = ∑ j, entry R x j * v (inr j) := by
    rw [← left]; exact congrFun he.symm _
  have hr (j : J) : b * v (inr j) = ∑ t, entry R t j * v (inl t) := by
    rw [← right]; exact congrFun he.symm _
  calc
    _ = ∑ j, entry R i j * (b * v (inr j)) := by
      rw [sq, mul_assoc, hl, mul_sum]
      exact sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ = ∑ t, (∑ j, entry R i j * entry R t j) * v (inl t) := by
      simp only [hr, mul_sum, sum_mul, mul_assoc]
      exact sum_comm
    _ = _ := by
      simp only [D.overlap, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, one_mul,
        ite_mul, zero_mul, Fintype.sum_ite_eq]

private theorem point_sum (v : I ⊕ J → ℝ) (b : ℝ) (hb : 0 < b)
    (hz : ∑ i, v i = 0) (he : (liftGraph R).adjMatrix ℝ *ᵥ v = b • v) :
    ∑ i : I, v (inl i) = 0 := by
  have e : b * (∑ i : I, v (inl i)) = (k : ℝ) * ∑ j : J, v (inr j) := by
    calc
      _ = ∑ i, ∑ j, entry R i j * v (inr j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [← left]
        exact congrFun he.symm _
      _ = _ := by
        rw [sum_comm]
        simp only [← sum_mul, D.cols, ← mul_sum]
  rw [Fintype.sum_sum_type] at hz
  apply (mul_eq_zero.mp (show (b + k) * ∑ i : I, v (inl i) = 0 by
    rw [add_mul, e, ← mul_add, add_comm, hz, mul_zero])).resolve_left
  positivity

/-- No positive zero-sum eigenvalue can exceed the square root of the degree. -/
private theorem spectrum : SecondAtMost ((liftGraph R).adjMatrix ℝ) (Real.sqrt k) := by
  intro v b hv hz he
  by_contra! hb
  have hbpos := (Real.sqrt_nonneg _).trans_lt hb
  have hpos : (0 : ℝ) < b ^ 2 - k := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg k), Real.sqrt_nonneg (k : ℝ)]
  have eq (i : I) : (b ^ 2 - k) * v (inl i) =
      -(∑ t : I, if c i = c t then v (inl t) else 0) := by
    rw [sub_mul, D.square v b he, D.point_sum v b hbpos hz he]
    ring
  have same (i t : I) (hit : c i = c t) : v (inl i) = v (inl t) := by
    apply mul_left_cancel₀ hpos.ne'
    rw [eq i, eq t, hit]
  have zero (i : I) : v (inl i) = 0 := by
    let S := univ.filter (fun t : I => c i = c t)
    have hsum : (∑ t : I, if c i = c t then v (inl t) else 0) =
        (S.card : ℝ) * v (inl i) := by
      rw [← sum_filter]
      calc
        _ = ∑ _t ∈ S, v (inl i) :=
          sum_congr rfl fun t ht => (same i t (mem_filter.mp ht).2).symm
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have haux : (b ^ 2 - k + S.card) * v (inl i) = 0 := by
      rw [add_mul, eq, hsum, neg_add_cancel]
    exact (mul_eq_zero.mp haux).resolve_left
      (ne_of_gt (add_pos_of_pos_of_nonneg hpos (Nat.cast_nonneg _)))
  apply hv
  funext w
  rcases w with i | j
  · exact zero i
  · have hr := right (R := R) v j
    rw [he, Pi.smul_apply, smul_eq_mul] at hr
    simp only [zero,mul_zero,sum_const_zero] at hr
    exact (mul_eq_zero.mp hr).resolve_left hbpos.ne'

/-- Lift a finite regular incidence structure to a witness for attainable order. -/
theorem witness [Nonempty I] : 2 * Fintype.card I ∈ attainable k (Real.sqrt k) :=
  ⟨I ⊕ J, inferInstance, liftGraph R, inferInstance, D.connected, D.regular, D.spectrum, D.card⟩

end LiftData
end MooreGeometry
end
