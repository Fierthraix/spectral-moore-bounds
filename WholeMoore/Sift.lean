module

public import Box
public import Orthogonal

/-!
# Second moments over two disjoint prime ranges
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open Finset

abbrev PairIndex := Finset ℕ × Finset ℕ

def pairs (P : Finset ℕ) (D : ℕ) := shortSets P D ×ˢ shortSets P D
def support (i : PairIndex) := i.1 ∪ i.2
def per (r : ℕ) (i : PairIndex) := ∏ p ∈ support i, p^r
def termMean (g : ℕ → ℝ) (i : PairIndex) := if i.1=i.2 then score g i.1 else 0
def term (g : ℕ → ℝ) (B : ℕ → ℕ → ℕ → ℝ) (i : PairIndex) (u v : ℕ) :=
  factor g (B u v) i.1 * factor g (B u v) i.2

variable {P Q : Finset ℕ} {g : ℕ → ℝ} {D E : ℕ} {i : PairIndex}

theorem termMean_sum :
    ∑ i ∈ pairs P D, termMean g i = weightMass P g D := by
  simp [termMean,pairs,sum_product,weightMass]

theorem term_sum (B : ℕ → ℕ → ℕ → ℝ) (u v : ℕ) :
    ∑ i ∈ pairs P D, term g B i u v =
      (∑ s ∈ shortSets P D, factor g (B u v) s)^2 := by
  simp only [term,pairs,sum_product,sq,sum_mul_sum]

theorem support_sub (hi : i ∈ pairs P D) : support i ⊆ P := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hi
  exact union_subset (mem_powerset.mp (mem_filter.mp h₁).1)
    (mem_powerset.mp (mem_filter.mp h₂).1)

theorem per_range (hP : ∀ p ∈ P, Nat.Prime p) (hi : i ∈ pairs P D) (r : ℕ) :
    0 < per r i ∧ per r i ≤ D^(2*r) := by
  have hs := support_sub hi
  refine ⟨prod_pos (fun p hp => pow_pos (hP p (hs hp)).pos _),?_⟩
  unfold per
  rw [prod_pow,pow_mul]
  apply Nat.pow_le_pow_left
  obtain ⟨h₁,h₂⟩ := mem_product.mp hi
  have h : 0 < ∏ p ∈ i.1 ∩ i.2, p :=
    prod_pos fun p h => (hP p (hs (mem_union_left _ (mem_inter.mp h).1))).pos
  apply le_trans (Nat.le_mul_of_pos_right _ h)
  rw [support,prod_union_inter,sq]
  exact Nat.mul_le_mul (mem_filter.mp h₁).2 (mem_filter.mp h₂).2

theorem factor_bound {s : Finset ℕ} {B : ℕ → ℝ}
    (hg : ∀ p ∈ s, 0 ≤ g p ∧ g p ≤ 1/2) (hb : ∀ p ∈ s, B p=0 ∨ B p=1) :
    |factor g B s| ≤ 1 := by
  unfold factor
  rw [abs_prod]
  apply prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro p hp
  obtain ⟨h₀,h₁⟩ := hg p hp
  rw [abs_div,abs_of_pos (by linarith : 0 < 1-g p),div_le_one (by linarith),abs_le]
  rcases hb p hp with h|h <;> constructor <;> linarith

variable {B : ℕ → ℕ → ℕ → ℝ}

theorem term_bound (hi : i ∈ pairs P D) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1/2)
    (hb : ∀ p ∈ P, ∀ u v, B u v p=0 ∨ B u v p=1) (u v : ℕ) :
    |term g B i u v| ≤ 1 := by
  have h (s : Finset ℕ) (hs : s ⊆ support i) : |factor g (B u v) s| ≤ 1 :=
    factor_bound (fun p h => hg p (support_sub hi (hs h)))
      (fun p h => hb p (support_sub hi (hs h)) u v)
  rw [term, abs_mul]
  exact (mul_le_mul (h _ subset_union_left) (h _ subset_union_right) (abs_nonneg _)
    zero_le_one).trans (by simp)

theorem term_per (u v u' v' : ℕ)
    (he : ∀ p ∈ support i, B u v p = B u' v' p) :
    term g B i u v = term g B i u' v' := by
  have h (s : Finset ℕ) (hs : s ⊆ support i) :
      factor g (B u v) s = factor g (B u' v') s :=
    prod_congr rfl fun p hp => by rw [he p (hs hp)]
  exact congrArg₂ (· * ·) (h _ subset_union_left) (h _ subset_union_right)

structure Small (P : Finset ℕ) (g : ℕ → ℝ) (B : ℕ → ℕ → ℕ → ℝ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  bound : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1/2
  bit : ∀ p ∈ P, ∀ u v, B u v p=0 ∨ B u v p=1
  period : ∀ p ∈ P, ∀ u v u' v', u ≡ u' [MOD p^2] → v ≡ v' [MOD p^2] → B u v p = B u' v' p
  mean : ∀ p ∈ P, (∑ u ∈ range (p^2), ∑ v ∈ range (p^2), B u v p) =
    ((↑(p^2:ℕ):ℝ)^2 * g p)

structure Large (P : Finset ℕ) (g : ℕ → ℝ) (B : ℕ → ℕ → ℕ → ℝ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  bound : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1/2
  bit : ∀ p ∈ P, ∀ u v, B u v p=0 ∨ B u v p=1
  period : ∀ p ∈ P, ∀ u v v', v ≡ v' [MOD p] → B u v p = B u v' p
  mean : ∀ p ∈ P, ∀ u, (∑ v ∈ range p, B u v p) = (p:ℝ) * g p

theorem Small.control (h : Small P g B) (hi : i ∈ pairs P D) :
    0 < per 2 i ∧ per 2 i ≤ D^4 ∧ (∀ v, Period (per 2 i) (fun u => term g B i u v)) ∧
      (∀ u, Period (per 2 i) (term g B i u)) ∧ (∀ u v, |term g B i u v| ≤ 1) ∧
      avg (per 2 i) (fun u => avg (per 2 i) (term g B i u)) = termMean g i := by
  obtain ⟨hd,hD⟩ := per_range h.prime hi 2
  have hs := support_sub hi
  refine ⟨hd,hD,?_,?_,term_bound hi h.bound h.bit,?_⟩
  · intro v u w hu
    exact term_per u v w v fun p hp =>
      h.period p (hs hp) _ _ _ _ (hu.of_dvd (dvd_prod_of_mem (fun q : ℕ => q^2) hp)) (Nat.ModEq.refl _)
  · intro u v w hv
    exact term_per u v u w fun p hp =>
      h.period p (hs hp) _ _ _ _ (Nat.ModEq.refl _) (hv.of_dvd (dvd_prod_of_mem (fun q : ℕ => q^2) hp))
  · have ht := orthogonal_two (fun p => p^2) g B i.1 i.2
      (fun p hp => pow_pos (h.prime p (hs hp)).pos _)
      (fun p hp q hq hn => (((Nat.coprime_primes (h.prime p (hs hp))
        (h.prime q (hs hq))).mpr hn).pow_left _).pow_right _)
      (fun p hp => h.period p (hs hp)) (fun p hp => h.bit p (hs hp))
      (fun p hp => h.mean p (hs hp))
    change (∑ u ∈ range (per 2 i), ∑ v ∈ range (per 2 i), term g B i u v) =
      (per 2 i:ℝ)^2*termMean g i at ht
    unfold avg
    simp only [div_eq_mul_inv,←sum_mul,ht]
    field_simp

theorem Large.control (h : Large P g B) (hi : i ∈ pairs P D) :
    0 < per 1 i ∧ per 1 i ≤ D^2 ∧ (∀ u, Period (per 1 i) (term g B i u)) ∧
      (∀ u v, |term g B i u v| ≤ 1) ∧ (∀ u, avg (per 1 i) (term g B i u) = termMean g i) ∧
      0 ≤ termMean g i := by
  obtain ⟨hd,hD⟩ := per_range h.prime hi 1
  have hs := support_sub hi
  refine ⟨hd,hD,?_,term_bound hi h.bound h.bit,?_,?_⟩
  · intro u v w hv
    exact term_per u v u w fun p hp =>
      h.period p (hs hp) _ _ _ (hv.of_dvd (by simp only [per,pow_one]; exact dvd_prod_of_mem (fun q : ℕ => q) hp))
  · intro u
    have ht := orthogonal_one id g (B u) i.1 i.2
      (fun p hp => (h.prime p (hs hp)).pos)
      (fun p hp q hq hn => ((Nat.coprime_primes (h.prime p (hs hp))
        (h.prime q (hs hq))).mpr hn))
      (fun p hp => h.period p (hs hp) u) (fun p hp => h.bit p (hs hp) u)
      (fun p hp => h.mean p (hs hp) u)
    unfold avg
    rw [div_eq_iff (by positivity),mul_comm (termMean g i)]
    simpa only [term,termMean,per,support,pow_one,id_eq] using ht
  · unfold termMean
    split
    · apply prod_nonneg
      intro p hp
      obtain ⟨h₀,h₁⟩ := h.bound p (hs (mem_union_left _ hp))
      exact div_nonneg h₀ (by linarith)
    · exact le_rfl

theorem weightMass_ge_one (hD : 1 ≤ D) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1/2) :
    1 ≤ weightMass P g D := by
  have ht : ∅ ∈ shortSets P D := by simp [shortSets,hD]
  have hh (s) (h : s ∈ shortSets P D) : 0 ≤ score g s := by
    apply prod_nonneg
    intro p hp
    obtain ⟨h₀,h₁⟩ := hg p (mem_powerset.mp (mem_filter.mp h).1 hp)
    exact div_nonneg h₀ (by linarith)
  simpa only [weightMass,score,prod_empty] using single_le_sum hh ht

end
end MooreDensity

