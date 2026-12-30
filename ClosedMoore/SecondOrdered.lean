module

public import Thirty

/-!
# Identification with Mathlib's descending adjacency eigenvalue list
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {V : Type} [Fintype V] [DecidableEq V]
variable {A : Matrix V V ℝ} {k b : ℝ}

theorem high_sum (ha : Regular A k) (hs : SecondAtMost A b) (H : A.IsHermitian)
    {j : V} (hj : b < H.eigenvalues j) :
    (∑ i, vec H j i) ≠ 0 ∧ H.eigenvalues j = k := by
  have he : A *ᵥ vec H j = H.eigenvalues j • vec H j := H.mulVec_eigenvectorBasis j
  have hn : (∑ i, vec H j i) ≠ 0 := fun h => hj.not_ge (hs _ _ (vec_ne_zero H j) h he)
  have ht := reg_sum ha (vec H j)
  rw [he] at ht
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum] at ht
  exact ⟨hn,mul_right_cancel₀ hn ht⟩

theorem high_unique (ha : Regular A k) (hs : SecondAtMost A b) (H : A.IsHermitian)
    {i j : V} (hi : b < H.eigenvalues i) (hj : b < H.eigenvalues j) : i = j := by
  by_contra h
  obtain ⟨_,h1⟩ := high_sum ha hs H hi
  obtain ⟨nz,h2⟩ := high_sum ha hs H hj
  let t := fun j => ∑ x, vec H j x
  let v := t j • vec H i - t i • vec H j
  have hv : v ≠ 0 := by
    intro e
    have ht := congrArg (fun w => star (H.eigenvectorUnitary : Matrix V V ℝ) *ᵥ w) e
    simp only [v,MooreGap.vec,mulVec_sub,mulVec_smul,H.star_eigenvectorUnitary_mulVec,mulVec_zero] at ht
    have hx := congrFun ht i
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.single_eq_same,Pi.single_eq_of_ne h,
      smul_eq_mul,mul_one,mul_zero,sub_zero,Pi.zero_apply] at hx
    exact nz hx
  have hs' : ∑ a, v a = 0 := by
    simp only [v,t,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← mul_sum]
    ring
  have he : A *ᵥ v = k • v := by
    have ei : A *ᵥ vec H i = H.eigenvalues i • vec H i := H.mulVec_eigenvectorBasis i
    have ej : A *ᵥ vec H j = H.eigenvalues j • vec H j := H.mulVec_eigenvectorBasis j
    simp only [v,mulVec_sub,mulVec_smul,ei,ej,h1,h2,smul_sub,smul_smul,mul_comm k]
  exact hi.not_ge (h1.trans_le (hs v k hv hs' he))

theorem basis_support (H : A.IsHermitian) {v : V → ℝ} {x : ℝ}
    (he : A *ᵥ v = x • v) (j : V) (hj : H.eigenvalues j ≠ x) :
    (star (H.eigenvectorUnitary : Matrix V V ℝ) *ᵥ v) j = 0 := by
  have ha := (isHermitian_iff_isSymm.mp H).eq
  have hh : A *ᵥ MooreGap.vec H j = H.eigenvalues j • MooreGap.vec H j :=
    H.mulVec_eigenvectorBasis j
  have eq := dotProduct_mulVec (MooreGap.vec H j) A v
  rw [← mulVec_transpose,ha,he,hh,smul_dotProduct,dotProduct_smul] at eq
  rw [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
  exact (mul_eq_mul_right_iff.mp eq.symm).resolve_left hj

theorem basis_line (H : A.IsHermitian) {v : V → ℝ} {x : ℝ}
    (he : A *ᵥ v = x • v) (i : V) (hb : ∀ j, j ≠ i → H.eigenvalues j ≠ x) :
    ∃ r : ℝ, v = r • MooreGap.vec H i := by
  let U := (H.eigenvectorUnitary : Matrix V V ℝ)
  let w := star U *ᵥ v
  have hw : w = w i • Pi.single i 1 := by
    ext j
    by_cases e : j=i
    · subst j
      simp
    · rw [Pi.smul_apply,Pi.single_eq_of_ne e,smul_zero]
      exact basis_support H he j (hb j e)
  refine ⟨w i,?_⟩
  have hu : U * star U = 1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  have ht : U *ᵥ w = v := by unfold w; rw [mulVec_mulVec,hu,one_mulVec]
  rw [hw,mulVec_smul] at ht
  rw [← ht]
  exact congrArg (w i • ·) (H.eigenvectorUnitary_mulVec i)

theorem above_cutoff (ha : Regular A k) (H : A.IsHermitian)
    (hn : 1 < Fintype.card V) (hs : H.eigenvalues₀ ⟨1,hn⟩ ≤ b)
    (hu : ∀ (v : V → ℝ) (x : ℝ), v ≠ 0 → A *ᵥ v = x • v → x ≤ k) :
    SecondAtMost A b := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let i := e ⟨0,by omega⟩
  have he {x : ℝ} (hx : b < x) (j : V) (hj : j ≠ i) : H.eigenvalues j ≠ x := by
    have hp : 1 ≤ (e.symm j).val := by
      by_contra! h
      have ht : e.symm j = ⟨0,by omega⟩ := Fin.ext (show (e.symm j).val = 0 by omega)
      exact hj (e.symm_apply_eq.mp ht)
    have ht := H.eigenvalues₀_antitone (show (⟨1,hn⟩ : Fin (Fintype.card V)) ≤ e.symm j from hp)
    exact (lt_of_le_of_lt (ht.trans hs) hx).ne
  intro v x hv hz hA
  by_contra! hx
  have hk := hx.trans_le (hu v x hv hA)
  have hc : A *ᵥ (fun _ => 1) = k • (fun _ : V => (1:ℝ)) := reg_const ha 1
  obtain ⟨r,hr⟩ := basis_line H hA i (he hx)
  obtain ⟨s,hs'⟩ := basis_line H hc i (he hk)
  have hsum : ∑ j, MooreGap.vec H i j ≠ 0 := by
    intro heq
    have Hs := congrArg (fun f : V → ℝ => ∑ j, f j) hs'
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,Pi.smul_apply,smul_eq_mul,← mul_sum,
      heq,mul_zero] at Hs
    have hn' : 0 < (Fintype.card V : ℝ) := by exact_mod_cast (show 0 < Fintype.card V by omega)
    exact hn'.ne' Hs
  rw [hr] at hz
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum] at hz
  rw [(mul_eq_zero.mp hz).resolve_right hsum,zero_smul] at hr
  exact hv hr

theorem second_iff_sorted (ha : Regular A k) (H : A.IsHermitian)
    (hn : 1 < Fintype.card V)
    (hu : ∀ (v : V → ℝ) (x : ℝ), v ≠ 0 → A *ᵥ v = x • v → x ≤ k) :
    SecondAtMost A b ↔ H.eigenvalues₀ ⟨1,hn⟩ ≤ b := by
  refine ⟨fun hs => ?_,fun h => above_cutoff ha H hn h hu⟩
  by_contra! ht
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let j : Fin (Fintype.card V) := ⟨0,by omega⟩
  have he (q : Fin (Fintype.card V)) : H.eigenvalues (e q) = H.eigenvalues₀ q :=
    congrArg H.eigenvalues₀ (e.symm_apply_apply q)
  have hg := ht.trans_le (H.eigenvalues₀_antitone (show j ≤ ⟨1,hn⟩ from Nat.zero_le _))
  have eq := high_unique ha hs H (i := e j) (j := e ⟨1,hn⟩)
    (by rw [he]; exact hg) (by rw [he]; exact ht)
  exact absurd (congrArg Fin.val (e.injective eq)) (by decide : (0:ℕ) ≠ 1)

omit [DecidableEq V] in
theorem upper_regular [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hg : G.IsRegularOfDegree d)
    (v : V → ℝ) (x : ℝ) (hv : v ≠ 0) (he : G.adjMatrix ℝ *ᵥ v = x • v) : x ≤ d := by
  obtain ⟨i,hi⟩ := max_row hv he
  have h (j : V) : |G.adjMatrix ℝ i j| = G.adjMatrix ℝ i j := by
    rw [adjMatrix_apply]; split <;> norm_num
  simp_rw [h] at hi
  exact hi.trans_eq ((reg_graph G hg).2 i)

omit [Fintype V] [DecidableEq V] in
theorem adjHermitian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian := isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix

/-- Mathlib orders this list from largest to smallest and starts at index zero. -/
def orderedOrders (b : ℝ) : Set ℕ :=
  {n | ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
    (G : SimpleGraph W) (_ : DecidableRel G.Adj) (hn : 1 < Fintype.card W),
    G.Connected ∧ G.IsRegularOfDegree 30 ∧
      (adjHermitian G).eigenvalues₀ ⟨1,hn⟩ ≤ b ∧ Fintype.card W = n}

theorem ordered_eq (b : ℝ) : orderedOrders b = ProjectiveMoore.attainable 30 b := by
  ext n
  constructor
  · rintro ⟨W,fw,ew,G,dg,hn,hc,hr,hs,he⟩
    have := hc.nonempty
    exact ⟨W,fw,G,dg,hc,hr,(second_iff_sorted (reg_graph _ hr) (adjHermitian G)
      hn (upper_regular G hr)).mpr hs,he⟩
  · rintro ⟨W,fw,G,dg,hc,hr,hs,he⟩
    classical
    have := hc.nonempty
    let i := Classical.arbitrary W
    have hn : 1 < Fintype.card W := by
      have hd : G.degree i < Fintype.card W := degree_lt_card_verts i
      rw [hr i] at hd
      omega
    exact ⟨W,fw,inferInstance,G,dg,hn,hc,hr,(second_iff_sorted (reg_graph _ hr)
      (adjHermitian G) hn (upper_regular G hr)).mp hs,he⟩

/-- An attained maximum, including the upper endpoint, in the paper's ordering. -/
theorem thirty_ordered {b : ℝ} (hl : Real.sqrt 29 ≤ b) (hu : b ≤ Real.sqrt 30) :
    IsGreatest (orderedOrders b) 1742 := by
  rw [ordered_eq]
  exact thirty_closed hl hu

end
end SharpMoore
