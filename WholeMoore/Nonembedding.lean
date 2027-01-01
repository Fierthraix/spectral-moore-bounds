module

public import PlaneEdges
public import Mathlib.Combinatorics.Configuration

/-!
# Intermediate orders and restrictions of projective planes

Every deleted line can contain retained points from at most one point class.
This bounds the defect from the top and combines with its divisibility.
-/

@[expose] public section

namespace MooreGeometry

open Finset SimpleGraph SharpMoore MooreGap Configuration

/-- Divisibility alone forces the gap to be at least the square root
once the two highest candidates have been passed. -/
theorem arithmetic_gap {a k : ℕ} (h : a ∣ k * (k - 1)) (ha : a < k - 1) :
    k ≤ (k - a) ^ 2 := by
  let r := k - a
  have hr : 2 ≤ r := by unfold r; omega
  have he : k ≡ r [MOD a] := by
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (by unfold r; omega), show k - r = a by unfold r; omega]
  have hd : a ∣ r * (r - 1) := by
    apply Nat.modEq_zero_iff_dvd.mp
    have he' := he.sub (by omega : 1 ≤ k) (by omega : 1 ≤ r)
      (show 1 ≡ 1 [MOD a] from rfl)
    exact (he.mul he').symm.trans (Nat.modEq_zero_iff_dvd.mpr h)
  have hle := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < r) (by omega : 0 < r - 1)) hd
  change k ≤ r ^ 2
  have hr' : r + a = k := by unfold r; omega
  have hr1 : r - 1 + 1 = r := by omega
  nlinarith [congrArg (fun i => r * i) hr1]

variable {V : Type} [Fintype V] [DecidableEq V] {U W : Type*} [Membership U W]
  [ProjectivePlane U W] [Fintype U] [Fintype W] {k a : ℕ}

/-- The halves selected at x embed as points and lines by two injections
which preserve and reflect incidence. The values off the relevant halves
carry no conditions. -/
structure Restriction (G : SimpleGraph V) [DecidableRel G.Adj] (x : V)
    (f : V → U) (g : V → W) : Prop where
  points : Set.InjOn f ↑(oddSet G x)ᶜ
  lines : Set.InjOn g ↑(oddSet G x)
  incident : ∀ i ∈ (oddSet G x)ᶜ, ∀ j ∈ oddSet G x, G.Adj i j ↔ f i ∈ g j

variable {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} {f : V → U} {g : V → W}
  (D : Restriction G x f g)
include D

private theorem Restriction.missing (hk : ProjectivePlane.order U W = k)
    (hg : G.IsRegularOfDegree k) {i : V} (hi : i ∈ (oddSet G x)ᶜ) :
    ∃ l : W, f i ∈ l ∧ ∀ j ∈ oddSet G x, g j ≠ l := by
  classical
  by_contra! hn
  have hsub : univ.filter (fun l : W => f i ∈ l) ⊆ (G.neighborFinset i).image g := by
    intro l hl
    have hfi := (mem_filter.mp hl).2
    obtain ⟨j,hj,rfl⟩ := hn l hfi
    exact mem_image.mpr ⟨j, (G.mem_neighborFinset i j).mpr ((D.incident i hi j hj).mpr hfi), rfl⟩
  have hp := ProjectivePlane.lineCount_eq W (f i)
  rw [hk, lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] at hp
  have hle := (card_le_card hsub).trans card_image_le
  rw [card_neighborFinset_eq_degree, hg i] at hle
  omega

variable [Nonempty V]

omit [Fintype U] [Fintype W] in
private theorem Restriction.same (h : Setup G k (Real.sqrt k)) (hk : 17 ≤ k)
    {i j : V} (hi : i ∈ (oddSet G x)ᶜ) (hj : j ∈ (oddSet G x)ᶜ)
    {l : W} (hli : f i ∈ l) (hlj : f j ∈ l) (hl : ∀ t ∈ oddSet G x, g t ≠ l) :
    j ∈ twins G i := by
  by_contra hn
  have hne : i ≠ j := fun e => hn (e ▸ self_twin h i)
  have hn' : f i ≠ f j := fun e => hne (D.points hi hj e)
  have ho : j ∉ oddSet G i := by
    rw [same_odd h (Or.inr hk) (mem_compl.mp hi)]
    exact mem_compl.mp hj
  have he := common_or_class h hne ho
  rw [ite_eq_right hn] at he
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (common G i j).card by omega)
  obtain ⟨hit,hjt⟩ := mem_inter.mp ht
  have hit' := (G.mem_neighborFinset i t).mp hit
  have hjt' := (G.mem_neighborFinset j t).mp hjt
  have htx := (flip_side h (Or.inr hk) x hit'.symm).mpr (mem_compl.mp hi)
  exact hl t htx ((HasLines.existsUnique_line U W _ _ hn').unique
    ⟨(D.incident i hi t htx).mp hit', (D.incident j hj t htx).mp hjt'⟩ ⟨hli,hlj⟩)

/-- A deleted line contains at most one class of retained points. Counting gives
the reverse bound to the divisibility obstruction. -/
theorem Restriction.gap (h : Setup G k (Real.sqrt k)) (hk : 17 ≤ k)
    (ho : ProjectivePlane.order U W = k)
    (hn : Fintype.card V = 2 * (k * (k - 1) + a)) :
    (k - a) ^ 2 ≤ k := by
  classical
  obtain ⟨d, _, hdk, _, hd, ht⟩ := defect h (Or.inr hk) x
  have hda : d = a := by omega
  subst d
  let P := (oddSet G x)ᶜ
  let M := ((oddSet G x).image g)ᶜ
  let S (l : W) := P.filter fun i => f i ∈ l
  have hcover : P ⊆ M.biUnion S := by
    intro i hi
    obtain ⟨l,hli,hl⟩ := D.missing ho h.reg hi
    have hm : l ∈ M := mem_compl.mpr (by
      intro him
      obtain ⟨j,hj,he⟩ := mem_image.mp him
      exact hl j hj he)
    exact mem_biUnion.mpr ⟨l,hm,mem_filter.mpr ⟨hi,hli⟩⟩
  have hcount (l : W) (hm : l ∈ M) : (S l).card ≤ a := by
    by_cases he : (S l).Nonempty
    · obtain ⟨i,hi⟩ := he
      have hsub : S l ⊆ twins G i := by
        intro j hj
        obtain ⟨hip,hli⟩ := mem_filter.mp hi
        obtain ⟨hjp,hlj⟩ := mem_filter.mp hj
        exact D.same h hk hip hjp hli hlj fun t ht he =>
          mem_compl.mp hm (mem_image.mpr ⟨t,ht,he⟩)
      exact (card_le_card hsub).trans_eq (ht i)
    · rw [not_nonempty_iff_eq_empty.mp he, card_empty]; omega
  have hsize := (card_le_card hcover).trans
    (card_biUnion_le.trans (sum_le_card_nsmul M (fun l => (S l).card) a hcount))
  rw [smul_eq_mul] at hsize
  have hs := side_size h (Or.inr hk) x
  have hp : P.card = k * (k - 1) + a := by
    unfold P
    have := card_compl_add_card (oddSet G x)
    omega
  have hident : k * (k - 1) + k = k ^ 2 := by
    have hk' : k - 1 + 1 = k := by omega
    nlinarith [congrArg (fun i => k * i) hk']
  have hM : M.card + a = 2 * k + 1 := by
    unfold M
    rw [card_compl, card_image_of_injOn D.lines, ProjectivePlane.card_lines U W, ho]
    omega
  rw [hp] at hsize
  have hka : k - a + a = k := by omega
  nlinarith [congrArg (fun i => i * a) hM, congrArg (fun i => i ^ 2) hka,
    congrArg (fun i => i * a) hka]

/-- At any degree at least 17, an induced restriction from a plane of that
degree can only have one of the two top parameters, or the square-degree
parameter a = k − √k. -/
theorem Restriction.cases (hk : 17 ≤ k) (ho : ProjectivePlane.order U W = k)
    (hg : G.IsRegularOfDegree k)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt k)) (ha : 1 ≤ a)
    (hn : Fintype.card V = 2 * (k * (k - 1) + a)) :
    a = k ∨ a = k - 1 ∨ (k - a) ^ 2 = k := by
  have he : 2*(k:ℝ)*((k:ℝ)-1) < Fintype.card V := by
    rw [mul_assoc,← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ k)]
    exact_mod_cast (show 2*(k*(k-1)) < Fintype.card V by omega)
  have h : Setup G k (Real.sqrt k) :=
    ⟨hg,hs,he,by omega,Real.sq_sqrt (by positivity),Real.sqrt_pos.mpr (by positivity)⟩
  obtain ⟨d,_,hdk,hdiv,hd,_⟩ := defect h (Or.inr hk) x
  have hda : d = a := by omega
  subst d
  by_cases hlow : a < k - 1
  · exact Or.inr (Or.inr (le_antisymm (D.gap h hk ho hn) (arithmetic_gap hdiv hlow)))
  · omega

/-- For a prime predecessor there is no intermediate such embedding, in
either orientation of the point and line halves. -/
theorem no_restriction (hk : 17 ≤ k) (hp : (k - 1).Prime)
    (ho : ProjectivePlane.order U W = k)
    (hg : G.IsRegularOfDegree k)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt k)) (ha : 1 ≤ a) (hlow : a < k - 1)
    (hn : Fintype.card V = 2 * (k * (k - 1) + a)) : False := by
  have he := D.cases hk ho hg hs ha hn
  rcases he with he|he|he
  · omega
  · omega
  let r := k - a
  have hr : r ^ 2 = k := he
  have hrbig : 4 < r := by
    by_contra! hh
    nlinarith
  have hprod : (r - 1) * (r + 1) = k - 1 := by
    have h1 : r - 1 + 1 = r := by omega
    have h2 : k - 1 + 1 = k := by omega
    nlinarith [congrArg (fun i => i * (r + 1)) h1]
  have hd : r - 1 ∣ k - 1 := ⟨r + 1, hprod.symm⟩
  rcases (Nat.dvd_prime hp).mp hd with he|he
  · omega
  · unfold r at he; omega

end MooreGeometry
