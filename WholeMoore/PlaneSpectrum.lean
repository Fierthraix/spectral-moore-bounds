module

public import GeneralRigidity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Spectral characterization at the projective-plane order

The converse here starts with the incidence axioms alone. Adjacency squared
on either part is (d-1)I + J. A positive eigenvalue on the zero-sum subspace
has an eigenvector summing to zero on each part separately, and the
difference of two shifted columns realizes the positive square root.
-/

@[expose] public section
namespace SharpMoore.General
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {V : Type} [Fintype V] [DecidableEq V]
variable {d : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {P L : Finset V}

namespace ProjectiveDesign
variable (D : ProjectiveDesign G d P L)
include D

theorem dual : ProjectiveDesign G d L P := by
  refine ⟨D.large,D.line_count,D.point_count,D.separated.symm,?_,D.degree,
    fun i j e => (D.across i j e).symm,D.meet,D.join⟩
  rw [union_comm,D.cover]

theorem order_eq : Fintype.card V = 2*(d*(d-1)+1) := by
  rw [← card_univ,← D.cover,card_union_of_disjoint D.separated,D.point_count,D.line_count]
  omega

theorem sides (i : V) : i ∈ P ∨ i ∈ L := mem_union.mp (by rw [D.cover]; exact mem_univ i)

theorem across_point {i j : V} (hi : i ∈ P) (he : G.Adj i j) : j ∈ L :=
  ((D.across i j he).resolve_right (fun h => disjoint_left.mp D.separated hi h.1)).2

theorem column_square {i : V} (hi : i ∈ P) (x : V) :
    (G.adjMatrix ℝ * G.adjMatrix ℝ) x i =
      (if x ∈ P then 1 else 0) + ((d:ℝ)-1) * (Pi.single i 1 : V → ℝ) x := by
  rw [adj_common]
  by_cases e : x = i
  · subst x
    simp [common,D.degree,hi]
  rw [Pi.single_eq_of_ne e,mul_zero,add_zero]
  split
  next hx =>
    obtain ⟨y,⟨_,hxy,hiy⟩,hu⟩ := D.join x hx i hi e
    have he : common G x i = {y} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨by simp [common,hxy,hiy],?_⟩
      intro z hz
      simp only [common,mem_inter,mem_neighborFinset] at hz
      exact hu z ⟨D.across_point hx hz.1,hz⟩
    simp [he]
  next hx =>
    have he : common G x i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      simp only [common,mem_inter,mem_neighborFinset] at hy
      exact disjoint_left.mp D.separated
        (D.dual.across_point ((D.sides x).resolve_left hx) hy.1) (D.across_point hi hy.2)
    simp [he]

theorem reachable_same {i j : V} (hi : i ∈ P) (hj : j ∈ P) : G.Reachable i j := by
  by_cases h : i = j
  · exact h ▸ Reachable.rfl
  obtain ⟨x,⟨_,hix,hjx⟩,_⟩ := D.join _ hi _ hj h
  exact hix.reachable.trans hjx.symm.reachable

theorem reachable_point {i : V} (hi : i ∈ P) (j : V) : G.Reachable i j := by
  rcases D.sides j with hj|hj
  · exact D.reachable_same hi hj
  obtain ⟨x,hx⟩ := (G.degree_pos_iff_exists_adj j).mp
    (by rw [D.degree]; have := D.large; omega)
  exact (D.reachable_same hi (D.dual.across_point hj hx)).trans hx.symm.reachable

theorem connected : G.Connected := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < P.card by rw [D.point_count]; omega)
  exact (connected_iff_exists_forall_reachable G).mpr ⟨i,D.reachable_point hi⟩

theorem column_total (j : V) :
    ∑ i ∈ P, G.adjMatrix ℝ i j = if j ∈ L then (d:ℝ) else 0 := by
  split
  next hj =>
    rw [sum_subset (subset_univ P) ?_]
    · have e (i : V) : G.adjMatrix ℝ i j = G.adjMatrix ℝ j i := by
        simp only [adjMatrix_apply,G.adj_comm i j]
      simp_rw [e]
      exact (reg_graph G D.degree).2 j
    · intro i _ hi
      have he : ¬G.Adj i j := fun e => hi (D.dual.across_point hj e.symm)
      simp [adjMatrix_apply,he]
  next hj =>
    apply sum_eq_zero
    intro i hi
    have he : ¬G.Adj i j := fun e => hj (D.across_point hi e)
    simp [adjMatrix_apply,he]

theorem positive_sum {v : V → ℝ} {t : ℝ} (ht : 0 < t)
    (hz : ∑ i, v i = 0) (he : G.adjMatrix ℝ *ᵥ v = t • v) : ∑ i ∈ P, v i = 0 := by
  have e : t * (∑ i ∈ P, v i) = (d:ℝ) * ∑ i ∈ L, v i := by
    have ha : ∑ i ∈ P, (G.adjMatrix ℝ *ᵥ v) i = t * ∑ i ∈ P, v i := by
      rw [he,mul_sum]; rfl
    rw [← ha]
    simp only [mulVec,dotProduct]
    rw [sum_comm]
    simp_rw [← sum_mul,D.column_total,ite_mul,zero_mul]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]
  rw [← D.cover,sum_union D.separated] at hz
  apply (mul_eq_zero.mp (show (t+d)*(∑ i ∈ P, v i) = 0 by
    rw [add_mul,e,← mul_add,add_comm,hz,mul_zero])).resolve_left
  positivity

/-- On each part the adjacency square is (d-1)I + J. -/
theorem square_apply {i : V} (hi : i ∈ P) (v : V → ℝ) :
    ((G.adjMatrix ℝ * G.adjMatrix ℝ) *ᵥ v) i = ∑ j ∈ P, v j + ((d:ℝ)-1) * v i := by
  have hr : (G.adjMatrix ℝ * G.adjMatrix ℝ) i =
      (fun j => if j ∈ P then 1 else 0) + ((d:ℝ)-1) • (Pi.single i 1 : V → ℝ) := by
    ext j
    have hcommon : common G i j = common G j i := inter_comm _ _
    rw [adj_common,hcommon,← adj_common,D.column_square hi]
    rfl
  rw [mulVec,hr,add_dotProduct,smul_dotProduct,single_dotProduct,one_mul,smul_eq_mul]
  simp only [dotProduct,ite_mul,one_mul,zero_mul]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

theorem second_upper : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt ((d:ℝ)-1)) := by
  intro v t hv hz he
  by_contra! ht
  have hp := lt_of_le_of_lt (Real.sqrt_nonneg _) ht
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have hs : ((G.adjMatrix ℝ * G.adjMatrix ℝ) *ᵥ v) i = ((d:ℝ)-1) * v i := by
    rcases D.sides i with hip|hil
    · rw [D.square_apply hip,D.positive_sum hp hz he,zero_add]
    · rw [D.dual.square_apply hil,D.dual.positive_sum hp hz he,zero_add]
  rw [← mulVec_mulVec,he,mulVec_smul,he,smul_smul,Pi.smul_apply,smul_eq_mul] at hs
  have ht' := mul_right_cancel₀ hi hs
  rw [← ht',← sq,Real.sqrt_sq hp.le] at ht
  exact lt_irrefl _ ht

/-- The bound is attained by a difference of two shifted point columns. -/
theorem second_lower {b : ℝ} (hs : SecondAtMost (G.adjMatrix ℝ) b) :
    Real.sqrt ((d:ℝ)-1) ≤ b := by
  let r := Real.sqrt ((d:ℝ)-1)
  have hd := D.large
  have hd' : (17:ℝ) ≤ d := by exact_mod_cast hd
  have hr : r^2 = (d:ℝ)-1 := Real.sq_sqrt (by linarith)
  have hp : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hcard : 1 < P.card := by
    rw [D.point_count]
    have := Nat.mul_pos (by omega : 0 < d) (by omega : 0 < d-1)
    omega
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hcard
  have hne : ¬G.Adj i j :=
    fun e => disjoint_left.mp D.separated hj (D.across_point hi e)
  let z := u G r i - u G r j
  have hz : z ≠ 0 := by
    intro e
    have eq := congrFun (sub_eq_zero.mp e : u G r i = u G r j) i
    simp [u,adjMatrix_apply,hij,hne] at eq
    exact hp.ne' eq
  have ht : ∑ a, z a = 0 := by
    simp only [z,Pi.sub_apply,sum_sub_distrib,u,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      sum_add_distrib,reg_sum (reg_graph G D.degree),← mul_sum]
    simp
  apply hs _ r hz ht
  simp only [z,u,mulVec_sub,mulVec_add,mulVec_smul,mulVec_mulVec]
  ext a
  simp only [mulVec_single_one,col,transpose_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,D.column_square hi,D.column_square hj,← hr]
  ring

theorem exact_cutoff (b : ℝ) :
    SecondAtMost (G.adjMatrix ℝ) b ↔ Real.sqrt ((d:ℝ)-1) ≤ b :=
  ⟨D.second_lower,fun hb v t hv hz he => (D.second_upper v t hv hz he).trans hb⟩

end ProjectiveDesign

/-- A graph at the projective-plane order meets a cutoff at most √d exactly
when it has the stated incidence design and the cutoff is at least √(d-1). -/
theorem design_iff (G : SimpleGraph V) [DecidableRel G.Adj] {b : ℝ}
    (hd : 17 ≤ d) (hb : b ≤ Real.sqrt d) :
    (G.IsRegularOfDegree d ∧ SecondAtMost (G.adjMatrix ℝ) b ∧
      Fintype.card V = 2*(d*(d-1)+1)) ↔
      (∃ P L, ProjectiveDesign G d P L) ∧ Real.sqrt ((d:ℝ)-1) ≤ b := by
  constructor
  · rintro ⟨hg,hs,hn⟩
    obtain ⟨P,L,D⟩ := extremizer G hd hb hg hs hn
    exact ⟨⟨P,L,D⟩,D.second_lower hs⟩
  · rintro ⟨⟨P,L,D⟩,hl⟩
    exact ⟨D.degree,(D.exact_cutoff b).mpr hl,D.order_eq⟩

end
end SharpMoore.General
