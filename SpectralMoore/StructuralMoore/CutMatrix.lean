module

public import OddCut
public import Mathlib.Data.Matrix.Mul

/-!
# Binary matrix certificates for the parity criterion

The directed Laplacian is taken over the two-element field. Its kernel
consists exactly of colorings whose crossing degree is even at every
vertex. A single matrix product can certify that all such colorings
are constant, without enumerating subsets.
-/

@[expose] public section
namespace MooreArithmetic
open Matrix

/-- A row at p records the edges from p to nonresidues modulo p. -/
def residueAdj (s : Finset ℕ) : Matrix s s (ZMod 2) :=
  Matrix.of fun p q => if jacobiSym (q.val : ℤ) p.val = -1 then 1 else 0

/-- The row-sum Laplacian of the directed nonresidue relation. -/
def residueLap (s : Finset ℕ) : Matrix s s (ZMod 2) :=
  Matrix.diagonal (fun p => ∑ q, residueAdj s p q) - residueAdj s

/-- A coloring by membership in t. -/
def cutVector (s t : Finset ℕ) : s → ZMod 2 :=
  fun q => if q.val ∈ t then 1 else 0

/-- A binary Laplacian times a coloring counts its crossing edges modulo two. -/
theorem residueLap_apply (s t : Finset ℕ) (p : s) :
    (residueLap s *ᵥ cutVector s t) p = ((crossing s t p.val).card : ZMod 2) := by
  rw [residueLap, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal,
    Finset.sum_mul, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib,
    crossing, ← Finset.sum_boole, Finset.sum_subtype s (p := fun n => n ∈ s) (fun _ => Iff.rfl)]
  apply Finset.sum_congr rfl
  intro q _
  simp only [residueAdj, Matrix.of_apply, cutVector]
  by_cases hp : p.val ∈ t <;> by_cases hq : q.val ∈ t <;>
    by_cases he : jacobiSym (q.val : ℤ) p.val = -1 <;> simp [hp, hq, he]

private theorem no_odd_iff_zero (n : ℕ) : ¬ Odd n ↔ (n : ZMod 2) = 0 := by
  rw [Nat.not_odd_iff_even, Nat.even_iff, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

private theorem vector_of_binary {s : Finset ℕ} (x : s → ZMod 2) :
    ∃ t : Finset ℕ, x = cutVector s t := by
  let t := (Finset.univ.filter (fun p : s => x p = 1)).image Subtype.val
  refine ⟨t, ?_⟩
  funext p
  have ht : p.val ∈ t ↔ x p = 1 := by
    constructor
    · intro h
      obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp h
      rw [← show q = p from Subtype.ext hqp]
      exact (Finset.mem_filter.mp hq).2
    · intro h
      exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
  have hb : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  rcases hb (x p) with h | h <;> simp [cutVector, ht, h]

/-- The parity criterion is equivalent to having only constant kernel vectors. -/
theorem oddCutOn_iff_kernel (s : Finset ℕ) :
    OddCutOn s ↔ ∀ x : s → ZMod 2, residueLap s *ᵥ x = 0 → ∀ i j : s, x i = x j := by
  constructor
  · intro hc x hx i j
    obtain ⟨t, rfl⟩ := vector_of_binary x
    have hsame : i.val ∈ t ↔ j.val ∈ t := by
      have h : ∀ u v : s, u.val ∈ t → v.val ∈ t := by
        intro u v hu
        by_contra hv
        obtain ⟨p, hp, ho⟩ := hc t ⟨u, u.property, hu⟩ ⟨v, v.property, hv⟩
        have h₀ := congrFun hx (⟨p, hp⟩ : s)
        rw [residueLap_apply, Pi.zero_apply] at h₀
        exact (no_odd_iff_zero _).mpr h₀ ho
      exact ⟨h i j, h j i⟩
    simp [cutVector, hsame]
  · rintro hc t ⟨i, hi, hit⟩ ⟨j, hj, hjt⟩
    by_contra hn
    have hz : residueLap s *ᵥ cutVector s t = 0 := by
      funext p
      rw [residueLap_apply, Pi.zero_apply, ← no_odd_iff_zero]
      exact fun h => hn ⟨p, p.property, h⟩
    have h := hc _ hz ⟨i, hi⟩ ⟨j, hj⟩
    simp [cutVector, hit, hjt] at h

/-- A matrix product certifies that every kernel vector equals its value
at a chosen root. This works for directed as well as symmetric graphs. -/
theorem oddCutOn_of_certificate {s : Finset ℕ} (root : s)
    (B : Matrix s s (ZMod 2))
    (cert : B * residueLap s = 1 - Matrix.of (fun _ j => if j = root then 1 else 0)) :
    OddCutOn s := by
  apply (oddCutOn_iff_kernel s).mpr
  intro x hx i j
  have h₀ : B *ᵥ residueLap s *ᵥ x = 0 := by rw [hx, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, cert, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h₀
  exact (congrFun h₀ i).trans (congrFun h₀ j).symm

end MooreArithmetic
