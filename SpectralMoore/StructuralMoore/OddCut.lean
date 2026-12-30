module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Nat.Squarefree

/-!
# A parity criterion on the prime factors of a squarefree integer

At a prime p draw an edge to q when q is a quadratic nonresidue modulo p.
The graph can be directed. A nonconstant two-coloring must have a vertex
with an odd number of outgoing edges crossing the cut. Such a vertex
witnesses a failed residue test for the divisor corresponding to the cut.
-/

@[expose] public section
namespace MooreArithmetic

/-- Neighbors of p with the opposite color, where t is one color class. -/
def crossing (s t : Finset ℕ) (p : ℕ) : Finset ℕ :=
  s.filter fun q => (p ∈ t ↔ q ∉ t) ∧ jacobiSym q p = -1

/-- Every nonconstant two-coloring has odd crossing degree at some vertex. -/
def OddCutOn (s : Finset ℕ) : Prop :=
  ∀ t : Finset ℕ, (∃ i ∈ s, i ∈ t) → (∃ j ∈ s, j ∉ t) →
    ∃ p ∈ s, Odd (crossing s t p).card

/-- The parity criterion on the distinct prime factors of M. -/
def OddCut (M : ℕ) : Prop := OddCutOn M.primeFactors

private theorem prod_jacobi_sign {p : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hn : ∀ q ∈ s, ¬ p ∣ q) :
    jacobiSym (↑(∏ q ∈ s, q) : ℤ) p =
      (-1) ^ (s.filter fun q : ℕ => jacobiSym q p = -1).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    have hz : jacobiSym q p ≠ 0 := by
      let _ : Fact (p.Prime) := ⟨hp⟩
      rw [← jacobiSym.legendreSym.to_jacobiSym, ne_eq, legendreSym.eq_zero_iff,
        Int.cast_natCast, ZMod.natCast_eq_zero_iff]
      exact hn q (Finset.mem_insert_self _ _)
    have hnf : q ∉ s.filter (fun q : ℕ => jacobiSym q p = -1) :=
      fun h => hq (Finset.mem_filter.mp h).1
    rw [Finset.prod_insert hq, Nat.cast_mul, jacobiSym.mul_left,
      ih (fun r hr => hn r (Finset.mem_insert_of_mem hr)), Finset.filter_insert]
    rcases jacobiSym.trichotomy q p with h | h | h
    · exact (hz h).elim
    · simp [h]
    · rw [ite_eq_left h, Finset.card_insert_of_notMem hnf, pow_succ, h, mul_comm]

private theorem nonsquare_prod {p : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime) (hps : p ∉ s)
    (ho : Odd (s.filter fun q : ℕ => jacobiSym q p = -1).card) :
    ¬ IsSquare (↑(∏ q ∈ s, q) : ZMod p) := by
  have hn : ∀ q ∈ s, ¬ p ∣ q := by
    intro q hq hd
    rcases (Nat.dvd_prime (hs q hq)).mp hd with h | rfl
    · exact hp.ne_one h
    · exact hps hq
  have hj := (prod_jacobi_sign hp s hn).trans ho.neg_one_pow
  simpa only [Int.cast_natCast] using ZMod.nonsquare_of_jacobiSym_eq_neg_one hj

/-- The parity criterion rules out any proper, nontrivial divisor for which
each prime sees a square on the opposite side of the divisor split. -/
theorem odd_cut_exclusion {M x : ℕ} (hs : Squarefree M) (hc : OddCut M)
    (hx : x ∣ M) (h1 : 1 < x) (hlt : x < M)
    (hres : ∀ p : ℕ, p.Prime → p ∣ M → ¬ p ∣ M / p →
      (p ∣ x → IsSquare (↑(M/x) : ZMod p)) ∧ (¬ p ∣ x → IsSquare (↑x : ZMod p))) :
    False := by
  have hsub := Nat.primeFactors_mono hx hs.ne_zero
  have hprod := Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd hx hs)
  have he : ∃ i ∈ M.primeFactors, i ∈ x.primeFactors := by
    obtain ⟨i, hi⟩ := Nat.nonempty_primeFactors.mpr h1
    exact ⟨i, hsub hi, hi⟩
  have hn : ∃ j ∈ M.primeFactors, j ∉ x.primeFactors := by
    apply (Finset.ssubset_iff_of_subset hsub).mp
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub, fun heq => hlt.ne ?_⟩
    rw [heq, Nat.prod_primeFactors_of_squarefree hs] at hprod
    exact hprod.symm
  obtain ⟨p, hp, ho⟩ := hc x.primeFactors he hn
  obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hexa : ¬ p ∣ M / p :=
    fun h => Nat.squarefree_iff_prime_squarefree.mp hs p hpr
      ((Nat.dvd_div_iff_mul_dvd hd).mp h)
  obtain ⟨hpos, hneg⟩ := hres p hpr hd hexa
  by_cases hpx : p ∈ x.primeFactors
  · have heq : crossing M.primeFactors x.primeFactors p =
        (M.primeFactors \ x.primeFactors).filter fun q : ℕ => jacobiSym q p = -1 := by
      ext q
      simp only [crossing, Finset.mem_filter, Finset.mem_sdiff, hpx, true_iff, and_assoc]
    rw [heq] at ho
    have hns := nonsquare_prod hpr _
      (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1)
      (fun h => (Finset.mem_sdiff.mp h).2 hpx) ho
    rw [Nat.prod_primeFactors_sdiff_of_squarefree hs hsub, hprod] at hns
    exact hns (hpos (Nat.dvd_of_mem_primeFactors hpx))
  · have heq : crossing M.primeFactors x.primeFactors p =
        x.primeFactors.filter fun q : ℕ => jacobiSym q p = -1 := by
      ext q
      simp only [crossing, Finset.mem_filter, hpx, false_iff, not_not]
      exact ⟨fun h => h.2, fun h => ⟨hsub h.1, h⟩⟩
    rw [heq] at ho
    have hns := nonsquare_prod hpr x.primeFactors
      (fun _ hq => Nat.prime_of_mem_primeFactors hq) hpx ho
    rw [hprod] at hns
    exact hns (hneg (fun h => hpx (hpr.mem_primeFactors h (by omega))))


/-- A single prime has no nontrivial cut. -/
theorem OddCutOn.singleton (p : ℕ) : OddCutOn {p} := by
  intro t h₁ h₂
  simp only [Finset.mem_singleton, exists_eq_left] at h₁ h₂
  exact (h₂ h₁).elim

/-- Attach a new leaf q to p. Only the edge from q to p is required.
There may also be an edge from p to q. This proves the parity criterion
for trees built from singleton sets by adjoining leaves. -/
theorem OddCutOn.insert_leaf {s : Finset ℕ} (hs : OddCutOn s)
    {p q : ℕ} (hp : p ∈ s) (hq : q ∉ s)
    (hout : ∀ i ∈ s, jacobiSym i q = -1 ↔ i = p)
    (hin : ∀ i ∈ s, jacobiSym q i = -1 → i = p) :
    OddCutOn (insert q s) := by
  intro t h₁ h₂
  by_cases hcol : q ∈ t ↔ p ∈ t
  · have h₁' : ∃ i ∈ s, i ∈ t := by
      obtain ⟨i, hi, hit⟩ := h₁
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact ⟨p, hp, hcol.mp hit⟩
      · exact ⟨i, his, hit⟩
    have h₂' : ∃ j ∈ s, j ∉ t := by
      obtain ⟨j, hj, hjt⟩ := h₂
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact ⟨p, hp, fun h => hjt (hcol.mpr h)⟩
      · exact ⟨j, hjs, hjt⟩
    obtain ⟨i, hi, ho⟩ := hs t h₁' h₂'
    refine ⟨i, Finset.mem_insert_of_mem hi, ?_⟩
    have hn : ¬ ((i ∈ t ↔ q ∉ t) ∧ jacobiSym q i = -1) := by
      rintro ⟨hc, hj⟩
      rw [hin i hi hj, hcol] at hc
      exact iff_not_self hc
    rwa [crossing, Finset.filter_insert, ite_eq_right hn]
  · refine ⟨q, Finset.mem_insert_self _ _, ?_⟩
    have heq : crossing (insert q s) t q = {p} := by
      apply Finset.ext
      intro i
      rw [crossing, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, hc, hj⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact (iff_not_self hc).elim
        · exact (hout i his).mp hj
      · rintro rfl
        refine ⟨Finset.mem_insert_of_mem hp, ?_, (hout i hp).mpr rfl⟩
        tauto
    rw [heq, Finset.card_singleton]
    exact odd_one

/-- On two prime factors a single directed nonresidue edge suffices. -/
theorem odd_cut_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hnr : ¬ IsSquare (p : ZMod q)) : OddCut (p*q) := by
  let _ : Fact (q.Prime) := ⟨hq⟩
  have hj : jacobiSym p q = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff']
    exact hnr
  rw [OddCut, Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors,
    hq.primeFactors, Finset.union_comm, Finset.singleton_union]
  apply (OddCutOn.singleton p).insert_leaf (Finset.mem_singleton_self p) (by simpa using hne.symm)
  · intro i hi
    rw [Finset.mem_singleton] at hi
    simp [hi, hj]
  · exact fun i hi _ => Finset.mem_singleton.mp hi

end MooreArithmetic
