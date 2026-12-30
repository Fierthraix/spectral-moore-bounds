module

public import SharpSides

/-!
# The common-neighbor relation partitions both sides into equal classes
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {s : ℝ}
variable (h : Setup G d s)
include h


theorem twin_same {i j : V} (e : j ∈ twins G i) : twins G j = twins G i := by
  have he : shell G j = shell G i := by
    ext a
    rw [mem_shell,mem_shell,rsymm j,rsymm i,twin_R h e (self_twin h i)]
  unfold twins oddSet
  rw [he]

theorem twin_iff {i j : V} : j ∈ twins G i ↔ twins G j = twins G i :=
  ⟨twin_same h,fun e => e ▸ self_twin h j⟩

omit h [Nonempty V] in
theorem twin_out {i j : V} (e : j ∈ twins G i) : j ∉ oddSet G i :=
  fun f => mem_compl.mp e (mem_union_right _ f)

variable (hn : 2*d^2 ≤ Fintype.card V ∨ 17 ≤ d)
include hn

theorem class_size (i : V) :
    2*((twins G i).card + d^2) = Fintype.card V + 2*d := by
  have := layers h hn i
  have := side_size h hn i
  have := shell_size h i
  omega

omit hn in
theorem common_or_class {i j : V} (e : i ≠ j) (f : j ∉ oddSet G i) :
    (common G i j).card = if j ∈ twins G i then 0 else 1 := by
  split
  next he =>
    have hu := twin_R h (self_twin h i) he i
    simpa [R,e,eq_comm] using hu
  next he =>
    have hh : j ∈ shell G i := by
      by_contra hf
      exact he (mem_compl.mpr (by simp [hf,f]))
    simpa [mem_shell,R,e] using hh

theorem same_odd {a i : V} (ha : a ∉ oddSet G i) : oddSet G a = oddSet G i := by
  apply eq_of_subset_of_card_le
  · intro u hv
    by_contra hne
    exact ha ((flip_three h hn i hv).mpr hne)
  · have := side_size h hn a
    have := side_size h hn i
    omega

theorem class_dvd (i : V) : (twins G i).card ∣ (oddSet G i)ᶜ.card := by
  let P := (oddSet G i)ᶜ
  let C := P.image (twins G)
  have hu : C.biUnion id = P := by
    ext j
    constructor
    · intro hj
      obtain ⟨T,ht,hj⟩ := mem_biUnion.mp hj
      obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
      apply mem_compl.mpr
      intro ho
      have hb := same_odd h hn (mem_compl.mp ha)
      exact twin_out hj (hb.symm ▸ ho)
    · intro hj
      exact mem_biUnion.mpr ⟨twins G j,mem_image_of_mem _ hj,self_twin h j⟩
  have hd : (↑C : Set (Finset V)).PairwiseDisjoint id := by
    intro A ha B hb hab
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp hb
    exact disjoint_left.mpr fun _ ha hb =>
      hab ((twin_same h ha).symm.trans (twin_same h hb))
  have hc : ∀ T ∈ C, (id T).card = (twins G i).card := by
    intro T ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    change (twins G j).card = _
    have := class_size h hn i
    have := class_size h hn j
    omega
  change _ ∣ P.card
  rw [← hu,card_biUnion hd,sum_congr rfl hc,sum_const,smul_eq_mul]
  exact dvd_mul_left _ _

theorem defect (i : V) : ∃ z : ℕ, 1 ≤ z ∧ z ≤ d ∧ z ∣ d*(d-1) ∧
    Fintype.card V = 2*(d*(d-1)+z) ∧ ∀ j, (twins G j).card = z := by
  let z := (twins G i).card
  have he : d*(d-1)+d = d^2 := by
    have ht : 1 ≤ d := by have := h.degree; omega
    nlinarith [congrArg (d * ·) (Nat.sub_add_cancel ht)]
  have ht : 1 ≤ z := card_pos.mpr ⟨i,self_twin h i⟩
  have hx : 2*(z+d^2) = Fintype.card V + 2*d := class_size h hn i
  have := count_final h
  have hs := side_size h hn i
  have hp := card_compl_add_card (oddSet G i)
  refine ⟨z,ht,by omega,?_,by omega,fun j => ?_⟩
  · have hc : z ∣ d*(d-1)+z := by
      rw [show d*(d-1)+z = (oddSet G i)ᶜ.card by omega]
      exact class_dvd h hn i
    simpa using Nat.dvd_sub hc (dvd_refl z)
  · have := class_size h hn j
    omega

omit h hn [DecidableEq V] in
theorem order_spectrum (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (hd : 17 ≤ d) (hg : G.IsRegularOfDegree d)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt d))
    (hn : 2*(d*(d-1)) < Fintype.card V) :
    ∃ z : ℕ, 1 ≤ z ∧ z ≤ d ∧ z ∣ d*(d-1) ∧ Fintype.card V = 2*(d*(d-1)+z) := by
  classical
  have he : 2*(d:ℝ)*((d:ℝ)-1) < Fintype.card V := by
    rw [mul_assoc,← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ d)]
    exact_mod_cast hn
  have hp : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
  have h : Setup G d (Real.sqrt d) := ⟨hg,hs,he,by omega,Real.sq_sqrt (by positivity),hp⟩
  obtain ⟨z,hz,hzd,hdiv,heq,_⟩ := defect h (Or.inr hd) (Classical.arbitrary V)
  exact ⟨z,hz,hzd,hdiv,heq⟩

end
end SharpMoore
