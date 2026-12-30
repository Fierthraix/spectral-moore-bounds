module

public import SignedCut

/-!
# A family of candidates from a binary matrix certificate

For a signed Laplacian L the identity BL = I − UV implies x = U(Vx)
for every kernel vector x. Hence only nonzero vectors of the smaller
coordinate space need be considered. No linear independence assumption
on the columns of U is required.
-/

@[expose] public section
namespace MooreArithmetic
open Matrix

/-- A certificate bounding the kernel by a space with d generators. -/
def FamilyCertificate (k : ℕ) {d : ℕ} (U : Matrix k.primeFactors (Fin d) (ZMod 2)) : Prop :=
  ∃ (B : Matrix k.primeFactors k.primeFactors (ZMod 2))
    (V : Matrix (Fin d) k.primeFactors (ZMod 2)),
    B * signedLap k.primeFactors = 1 - U * V

/-- Multiply exactly the primes whose indicator bit is one. -/
def supportProduct (s : Finset ℕ) (x : s → ZMod 2) : ℕ :=
  ∏ p : s, if x p = 1 then p.val else 1

/-- The possible nontrivial divisors are among the products obtained by
enumerating the nonzero d-bit combinations of generator columns. -/
def signedCandidates {k d : ℕ} (U : Matrix k.primeFactors (Fin d) (ZMod 2)) : Finset ℕ :=
  (Finset.univ.erase (0 : Fin d → ZMod 2)).image
    (fun z => supportProduct k.primeFactors (U *ᵥ z))

/-- The enumeration is exponential only in the number of supplied generators. -/
theorem signedCandidates_card {k d : ℕ} (U : Matrix k.primeFactors (Fin d) (ZMod 2)) :
    (signedCandidates U).card ≤ 2 ^ d - 1 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

/-- Squarefree divisors are recovered from their incidence vectors. -/
theorem supportProduct_cutVector {k y : ℕ} (hs : Squarefree k) (hy : y ∣ k) :
    supportProduct k.primeFactors (cutVector k.primeFactors y.primeFactors) = y := by
  have hsub := Nat.primeFactors_mono hy hs.ne_zero
  calc
    _ = ∏ p : k.primeFactors, if p.val ∈ y.primeFactors then p.val else 1 := by
      apply Finset.prod_congr rfl
      intro p _
      by_cases h : p.val ∈ y.primeFactors <;> simp [cutVector, h]
    _ = ∏ p ∈ k.primeFactors, if p ∈ y.primeFactors then p else 1 :=
      (Finset.prod_subtype k.primeFactors (p := fun p => p ∈ k.primeFactors)
        (fun _ => Iff.rfl) (fun p => if p ∈ y.primeFactors then p else 1)).symm
    _ = y := by
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hsub]
      exact Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd hy hs)

/-- A nonzero kernel vector has a nonzero binary coordinate vector. -/
theorem FamilyCertificate.coordinates {k d : ℕ}
    {U : Matrix k.primeFactors (Fin d) (ZMod 2)} (hcert : FamilyCertificate k U)
    {x : k.primeFactors → ZMod 2} (hx : signedLap k.primeFactors *ᵥ x = 0)
    (hn : x ≠ 0) : ∃ z : Fin d → ZMod 2, z ≠ 0 ∧ U *ᵥ z = x := by
  obtain ⟨B, V, cert⟩ := hcert
  have h₀ : B *ᵥ signedLap k.primeFactors *ᵥ x = 0 := by rw [hx, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, cert, Matrix.sub_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, sub_eq_zero] at h₀
  refine ⟨V *ᵥ x, ?_, h₀.symm⟩
  exact fun h => hn (by rw [h₀, h, Matrix.mulVec_zero])

/-- Every nontrivial divisor satisfying the signed residue conditions
belongs to the finite family supplied by the matrix certificate. -/
theorem signed_cut_mem {k y d : ℕ} {U : Matrix k.primeFactors (Fin d) (ZMod 2)}
    (hs : Squarefree k) (hcert : FamilyCertificate k U) (hy : y ∣ k) (h1 : 1 < y)
    (hres : ∀ p : ℕ, p.Prime → p ∣ k → ¬ p ∣ k / p →
      (p ∣ y → IsSquare (-(↑(k / y) : ZMod p))) ∧
      (¬ p ∣ y → IsSquare (↑y : ZMod p))) :
    y ∈ signedCandidates U := by
  have hn : cutVector k.primeFactors y.primeFactors ≠ 0 := by
    obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr h1
    intro hz
    have h := congrFun hz (⟨p, Nat.primeFactors_mono hy hs.ne_zero hp⟩ : k.primeFactors)
    simp [cutVector, hp] at h
  obtain ⟨z, hz, he⟩ := hcert.coordinates (signed_cut_kernel hs hy hres) hn
  apply Finset.mem_image.mpr
  refine ⟨z, Finset.mem_erase.mpr ⟨hz, Finset.mem_univ _⟩, ?_⟩
  rw [he, supportProduct_cutVector hs hy]

end MooreArithmetic
