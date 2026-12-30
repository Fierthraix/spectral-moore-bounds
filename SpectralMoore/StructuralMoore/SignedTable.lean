module

public import SignedCut

/-!
# Finite tables for signed certificates

A vector of prime labels and an ordinary binary matrix suffice. The
reindexing argument below avoids evaluating trial factorization on k.
-/

@[expose] public section
namespace MooreArithmetic
open Matrix

/-- Verify a factor list and a signed matrix certificate using any
finite index type. The inputs may be checked entrywise. -/
theorem signed_table {ι : Type} [Fintype ι] [DecidableEq ι] {k c : ℕ}
    (f : ι → ℕ) (root : ι) (A B : Matrix ι ι (ZMod 2)) (d v : ι → ZMod 2)
    (hp : ∀ i, (f i).Prime) (hi : Function.Injective f) (hk : ∏ i, f i = k)
    (hc : c ≠ 0)
    (ha : ∀ i j, A i j = if jacobiSym (f j) (f i) = -1 then 1 else 0)
    (hd : ∀ i, d i = minusBit (f i))
    (hv : ∀ i, v i = if f i ∣ c then 1 else 0)
    (hb : B * (diagonal (fun i => ∑ j, A i j) - A + diagonal d) =
      1 - Matrix.of (fun i j => if j = root then v i else 0)) :
    Squarefree k ∧ SignedCertificate k c := by
  have hprod : (∏ p ∈ Finset.univ.image f, p) = k := by
    rw [Finset.prod_image hi.injOn, hk]
  have hpr : k.primeFactors = Finset.univ.image f := by
    rw [← hprod]
    apply Nat.primeFactors_prod
    intro p h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
    exact hp i
  constructor
  · have hsq := Nat.squarefree_prod_primeFactors k
    rwa [hpr, hprod] at hsq
  let g : ι → k.primeFactors := fun i => ⟨f i, by rw [hpr]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
  have hg : Function.Bijective g := by
    refine ⟨fun i j h => hi (congrArg Subtype.val h), ?_⟩
    rintro ⟨p, h⟩
    rw [hpr] at h
    obtain ⟨i, -, he⟩ := Finset.mem_image.mp h
    exact ⟨i, Subtype.ext he⟩
  let e := Equiv.ofBijective g hg
  have he (i : ι) : (e i).val = f i := rfl
  have ha' : (residueAdj k.primeFactors).submatrix e e = A := by
    apply Matrix.ext
    intro i j
    rw [Matrix.submatrix_apply, residueAdj, Matrix.of_apply, he, he, ha]
  have hr (i : ι) : (∑ p, residueAdj k.primeFactors (e i) p) = ∑ j, A i j := by
    rw [← e.sum_comp (residueAdj k.primeFactors (e i)), ← ha']
    rfl
  have hl : (signedLap k.primeFactors).submatrix e e =
      diagonal (fun i => ∑ j, A i j) - A + diagonal d := by
    unfold signedLap residueLap
    simp only [Matrix.submatrix_add, Matrix.submatrix_sub, Pi.add_apply, Pi.sub_apply,
      Matrix.submatrix_diagonal_equiv, ha', Function.comp_def, hr, he, ← hd]
  have hv' (i : ι) : cutVector k.primeFactors c.primeFactors (e i) = v i := by
    rw [cutVector, he, hv]
    simp [Nat.mem_primeFactors, hp i, hc]
  refine ⟨e root, B.submatrix e.symm e.symm, ?_⟩
  apply (Matrix.reindex e.symm e.symm).injective
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_mul _ _ _ _ _ e.bijective,
    hl, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id, hb]
  apply Matrix.ext
  intro i j
  simp [Matrix.submatrix_apply, Matrix.one_apply, hv']

end MooreArithmetic
