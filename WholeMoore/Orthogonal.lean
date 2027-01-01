module

public import Factors
public import Mathlib.Data.Nat.ChineseRemainder

/-!
# Orthogonality over a full period

Independent local averages factor over pairwise coprime moduli. Each centered
indicator has mean zero and second moment g/(1-g), giving exact orthogonality
for products in one and two coordinates.
-/

@[expose] public section
namespace MooreDensity

open Finset

/-- Full-period independence, proved by counting the fibres of the CRT map. -/
theorem crt_prod (n : ℕ → ℕ) (f : ℕ → ℕ → ℝ) (s : Finset ℕ)
    (hpos : ∀ p ∈ s, 0 < n p)
    (hcop : ∀ p ∈ s, ∀ r ∈ s, p ≠ r → (n p).Coprime (n r))
    (hper : ∀ p ∈ s, ∀ u v : ℕ, u ≡ v [MOD n p] → f u p = f v p) :
    (∑ v ∈ range (∏ p ∈ s, n p), ∏ p ∈ s, f v p) =
      ∏ p ∈ s, ∑ v ∈ range (n p), f v p := by
  let P := ∏ p ∈ s, n p
  let π : Fin P → ((p : s) → Fin (n p)) := fun v p =>
    ⟨v.val % n p, Nat.mod_lt _ (hpos p p.property)⟩
  have hπ : Function.Bijective π := by
    apply (Fintype.bijective_iff_surjective_and_card π).mpr
    constructor
    · intro x
      let a (p : ℕ) := if hp : p ∈ s then (x ⟨p, hp⟩).val else 0
      have hn : ∀ p ∈ s, n p ≠ 0 := fun p hp => (hpos p hp).ne'
      have hc : (s : Set ℕ).Pairwise (Function.onFun Nat.Coprime n) :=
        fun {p} hp {r} hr h => hcop p hp r hr h
      let w := Nat.chineseRemainderOfFinset a n s hn hc
      refine ⟨⟨w.val, Nat.chineseRemainderOfFinset_lt_prod a n hn hc⟩, ?_⟩
      funext p
      apply Fin.ext
      change w.val % n p = (x p).val
      have hw : w.val % n p = a p % n p := w.property p p.property
      rw [hw, show a p = (x p).val by simp [a, p.property], Nat.mod_eq_of_lt (x p).isLt]
    · rw [Fintype.card_pi, Fintype.card_fin]
      simp only [Fintype.card_fin]
      exact (prod_attach s n).symm
  let a (p : s) (v : Fin (n p)) := f v p
  calc
    _ = ∑ v : Fin P, ∏ p ∈ s, f v p :=
      (Fin.sum_univ_eq_sum_range (fun v => ∏ p ∈ s, f v p) P).symm
    _ = ∑ x : (p : s) → Fin (n p), ∏ p : s, a p (x p) := by
      apply Fintype.sum_equiv (Equiv.ofBijective π hπ)
      intro v
      rw [← prod_attach s (f v)]
      apply prod_congr rfl
      intro p _
      exact hper p p.property v.val _ (Nat.mod_modEq v.val (n p)).symm
    _ = ∏ p : s, ∑ v : Fin (n p), a p v := (Fintype.prod_sum a).symm
    _ = _ := by
      rw [← prod_attach s (fun p => ∑ v ∈ range (n p), f v p)]
      apply prod_congr rfl
      intro p _
      exact Fin.sum_univ_eq_sum_range (fun v => f v p) (n p)

/-- The two-coordinate CRT follows from two one-coordinate applications. -/
theorem crt_prod_two (n : ℕ → ℕ) (f : ℕ → ℕ → ℕ → ℝ) (s : Finset ℕ)
    (hpos : ∀ p ∈ s, 0 < n p)
    (hcop : ∀ p ∈ s, ∀ r ∈ s, p ≠ r → (n p).Coprime (n r))
    (hper : ∀ p ∈ s, ∀ u v u' v' : ℕ, u ≡ u' [MOD n p] →
      v ≡ v' [MOD n p] → f u v p = f u' v' p) :
    let P := ∏ p ∈ s, n p
    (∑ u ∈ range P, ∑ v ∈ range P, ∏ p ∈ s, f u v p) =
      ∏ p ∈ s, ∑ u ∈ range (n p), ∑ v ∈ range (n p), f u v p := by
  intro P
  let a (u p : ℕ) := ∑ v ∈ range (n p), f u v p
  calc
    _ = ∑ u ∈ range P, ∏ p ∈ s, a u p := by
      apply sum_congr rfl
      intro u _
      exact crt_prod n (f u) s hpos hcop (fun p hp v v' hv => hper p hp u v u v' rfl hv)
    _ = _ := by
      apply crt_prod n a s hpos hcop
      intro p hp u u' hu
      exact sum_congr rfl fun v _ => hper p hp u v u' v hu rfl

/-- A centered bit, with the convention that division by zero yields zero. -/
private noncomputable def centered (g b : ℝ) : ℝ := (g - b) / (1 - g)

private theorem centered_sum {ι : Type} (S : Finset ι) (g : ℝ) (B : ι → ℝ)
    (hmean : ∑ i ∈ S, B i = S.card * g) :
    (∑ i ∈ S, centered g (B i)) = 0 := by
  simp only [centered, div_eq_mul_inv, ← sum_mul, sum_sub_distrib, sum_const,
    nsmul_eq_mul, hmean, sub_self, zero_mul]

private theorem centered_second {ι : Type} (S : Finset ι) (g : ℝ) (B : ι → ℝ)
    (hbit : ∀ i, B i = 0 ∨ B i = 1) (hmean : ∑ i ∈ S, B i = S.card * g) :
    (∑ i ∈ S, centered g (B i) * centered g (B i)) = S.card * (g / (1 - g)) := by
  by_cases hg : 1 - g = 0
  · simp [centered, hg]
  have h (i : ι) : centered g (B i) * centered g (B i) =
      (g * g + (1 - 2 * g) * B i) * ((1 - g)⁻¹ * (1 - g)⁻¹) := by
    unfold centered
    rcases hbit i with h | h <;> rw [h] <;> ring
  simp only [h, ← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hmean]
  field_simp
  ring

private noncomputable def term (s t : Finset ℕ) (p : ℕ) (g b : ℝ) : ℝ :=
  (if p ∈ s then centered g b else 1) * (if p ∈ t then centered g b else 1)

private noncomputable def moment (s t : Finset ℕ) (p : ℕ) (g : ℝ) : ℝ :=
  if p ∈ s ∧ p ∈ t then g / (1 - g) else 0

private theorem term_sum {ι : Type} (s t : Finset ℕ) (p : ℕ) (hp : p ∈ s ∪ t)
    (S : Finset ι) (g : ℝ) (B : ι → ℝ)
    (hbit : ∀ i, B i = 0 ∨ B i = 1) (hmean : ∑ i ∈ S, B i = S.card * g) :
    (∑ i ∈ S, term s t p g (B i)) = S.card * moment s t p g := by
  by_cases hs : p ∈ s
  · by_cases ht : p ∈ t
    · simpa only [term, moment, hs, ht, and_self, ite_true] using
        centered_second S g B hbit hmean
    · simp [term, moment, hs, ht, centered_sum S g B hmean]
  · have ht : p ∈ t := (mem_union.mp hp).resolve_left hs
    simp [term, moment, hs, ht, centered_sum S g B hmean]

private theorem prod_term (s t : Finset ℕ) (g B : ℕ → ℝ) :
    factor g B s * factor g B t = ∏ p ∈ s ∪ t, term s t p (g p) (B p) := by
  unfold term
  rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, union_inter_cancel_left,
    union_inter_cancel_right]
  rfl

private theorem prod_moment (s t : Finset ℕ) (g : ℕ → ℝ) :
    (∏ p ∈ s ∪ t, moment s t p (g p)) = if s = t then score g s else 0 := by
  by_cases h : s = t
  · subst t
    rw [union_idempotent, ite_eq_left rfl]
    apply prod_congr rfl
    intro p hp
    simp [moment, hp]
  · rw [ite_eq_right h]
    by_cases hs : s ⊆ t
    · have ht : ¬t ⊆ s := fun ht => h (Subset.antisymm hs ht)
      obtain ⟨p, hp, hp'⟩ := not_subset.mp ht
      exact prod_eq_zero (mem_union_right s hp) (by simp [moment, hp'])
    · obtain ⟨p, hp, hp'⟩ := not_subset.mp hs
      exact prod_eq_zero (mem_union_left t hp) (by simp [moment, hp'])

/-- The full-period inner product of two weights in one dimension. -/
theorem orthogonal_one (n : ℕ → ℕ) (g : ℕ → ℝ) (B : ℕ → ℕ → ℝ) (s t : Finset ℕ)
    (hpos : ∀ p ∈ s ∪ t, 0 < n p)
    (hcop : ∀ p ∈ s ∪ t, ∀ r ∈ s ∪ t, p ≠ r → (n p).Coprime (n r))
    (hper : ∀ p ∈ s ∪ t, ∀ u v : ℕ, u ≡ v [MOD n p] → B u p = B v p)
    (hbit : ∀ p ∈ s ∪ t, ∀ v, B v p = 0 ∨ B v p = 1)
    (hmean : ∀ p ∈ s ∪ t, (∑ v ∈ range (n p), B v p) = n p * g p) :
    let P := ∏ p ∈ s ∪ t, n p
    (∑ v ∈ range P, factor g (B v) s * factor g (B v) t) =
      (P : ℝ) * (if s = t then score g s else 0) := by
  intro P
  let f (v p : ℕ) := term s t p (g p) (B v p)
  have hf (p : ℕ) (hp : p ∈ s ∪ t) (u v : ℕ) (h : u ≡ v [MOD n p]) :
      f u p = f v p := by simp only [f, hper p hp u v h]
  calc
    _ = ∑ v ∈ range P, ∏ p ∈ s ∪ t, f v p :=
      sum_congr rfl fun v _ => prod_term s t g (B v)
    _ = ∏ p ∈ s ∪ t, ∑ v ∈ range (n p), f v p := crt_prod n f _ hpos hcop hf
    _ = ∏ p ∈ s ∪ t, (n p : ℝ) * moment s t p (g p) := by
      apply prod_congr rfl
      intro p hp
      simpa only [card_range] using term_sum s t p hp (range (n p)) (g p)
        (fun v => B v p) (hbit p hp) (by rw [card_range]; exact hmean p hp)
    _ = _ := by rw [prod_mul_distrib, prod_moment, ← Nat.cast_prod]

/-- The full-period inner product in two dimensions with the same coordinate moduli. -/
theorem orthogonal_two (n : ℕ → ℕ) (g : ℕ → ℝ) (B : ℕ → ℕ → ℕ → ℝ) (s t : Finset ℕ)
    (hpos : ∀ p ∈ s ∪ t, 0 < n p)
    (hcop : ∀ p ∈ s ∪ t, ∀ r ∈ s ∪ t, p ≠ r → (n p).Coprime (n r))
    (hper : ∀ p ∈ s ∪ t, ∀ u v u' v' : ℕ, u ≡ u' [MOD n p] →
      v ≡ v' [MOD n p] → B u v p = B u' v' p)
    (hbit : ∀ p ∈ s ∪ t, ∀ u v, B u v p = 0 ∨ B u v p = 1)
    (hmean : ∀ p ∈ s ∪ t,
      (∑ u ∈ range (n p), ∑ v ∈ range (n p), B u v p) = (n p : ℝ)^2 * g p) :
    let P := ∏ p ∈ s ∪ t, n p
    (∑ u ∈ range P, ∑ v ∈ range P, factor g (B u v) s * factor g (B u v) t) =
      (P : ℝ)^2 * (if s = t then score g s else 0) := by
  intro P
  let f (u v p : ℕ) := term s t p (g p) (B u v p)
  have hf (p : ℕ) (hp : p ∈ s ∪ t) (u v u' v' : ℕ) (hu : u ≡ u' [MOD n p])
      (hv : v ≡ v' [MOD n p]) : f u v p = f u' v' p := by
    simp only [f, hper p hp u v u' v' hu hv]
  calc
    _ = ∑ u ∈ range P, ∑ v ∈ range P, ∏ p ∈ s ∪ t, f u v p :=
      sum_congr rfl fun u _ => sum_congr rfl fun v _ => prod_term s t g (B u v)
    _ = ∏ p ∈ s ∪ t, ∑ u ∈ range (n p), ∑ v ∈ range (n p), f u v p :=
      crt_prod_two n f _ hpos hcop hf
    _ = ∏ p ∈ s ∪ t, (n p : ℝ)^2 * moment s t p (g p) := by
      apply prod_congr rfl
      intro p hp
      have hm := term_sum s t p hp (range (n p) ×ˢ range (n p)) (g p)
        (fun w => B w.1 w.2 p) (fun w => hbit p hp w.1 w.2)
        (by simpa only [sum_product, card_product, card_range, Nat.cast_mul, sq] using hmean p hp)
      simpa only [sum_product, card_product, card_range, Nat.cast_mul, sq] using hm
    _ = _ := by rw [prod_mul_distrib, prod_moment, prod_pow, ← Nat.cast_prod]

end MooreDensity
