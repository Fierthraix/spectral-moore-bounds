module

public import SoftTerm

/-!
# A lower bound for the interpolated square weight
-/

@[expose] public section
namespace MooreDensity.Soft
noncomputable section


open Finset
open scoped Classical

def changeAt (B : ℕ → ℝ) (q : ℕ) (x : ℝ) (p : ℕ) := if p=q then x else B p

theorem product_affine (S : Finset ℕ) (f : ℕ → ℝ → ℝ)
    (B : ℕ → ℝ) (q : ℕ)
    (hf : f q (B q)=(1-B q)*f q 0+B q*f q 1) :
    (∏ p ∈ S, f p (B p)) =
      (1-B q)*(∏ p ∈ S, f p (changeAt B q 0 p)) + B q*(∏ p ∈ S, f p (changeAt B q 1 p)) := by
  have he (T : Finset ℕ) (ht : q ∉ T) (x : ℝ) :
      (∏ p ∈ T, f p (changeAt B q x p)) = ∏ p ∈ T, f p (B p) := by
    refine prod_congr rfl fun p hp => ?_
    have h : p ≠ q := by rintro rfl; contradiction
    simp [changeAt,h]
  by_cases hq : q ∈ S
  · rw [← insert_erase hq,prod_insert (notMem_erase _ _),prod_insert (notMem_erase _ _),
      prod_insert (notMem_erase _ _),he _ (notMem_erase _ _),he _ (notMem_erase _ _)]
    simp only [changeAt,↓reduceIte,hf]
    ring
  · rw [he S hq,he S hq]; ring

theorem mass_affine (P : Finset ℕ) (g : ℕ → ℝ) (D : ℕ)
    (B : ℕ → ℝ) (q : ℕ) :
    mass P g D B = (1-B q)*mass P g D (changeAt B q 0) + B q*mass P g D (changeAt B q 1) := by
  unfold mass pair
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => product_affine (support i)
    (fun p x => aff i.1 i.2 p (g p) x) B q (by simp [aff])

theorem mass_square {P : Finset ℕ} {g B : ℕ → ℝ} {D : ℕ}
    (hb : ∀ p ∈ P, B p=0 ∨ B p=1) :
    mass P g D B = (∑ s ∈ shortSets P D, factor g B s)^2 := by
  trans ∑ i ∈ pairs P D, factor g B i.1 * factor g B i.2
  swap
  ·
    simp only [pairs,sum_product,sq,sum_mul_sum]
  unfold mass
  apply sum_congr rfl
  intro i hi
  have hh := support_sub hi
  unfold pair
  trans ∏ p ∈ support i, pureTerm i.1 i.2 p (g p) (B p)
  · exact prod_congr rfl fun p hp => aff_bit _ _ _ _ _ (hb p (hh hp))
  unfold pureTerm support
  rw [prod_mul_distrib,prod_ite_mem,prod_ite_mem,union_inter_cancel_left,union_inter_cancel_right]
  rfl

theorem pure_lower {P : Finset ℕ} (g : ℕ → ℝ) (D : ℕ) (B : ℕ → ℝ)
    (hb : ∀ p ∈ P, B p=0 ∨ B p=1) :
    survive P B*(weightMass P g D)^2 ≤ mass P g D B := by
  rw [mass_square hb]
  by_cases h : ∀ p ∈ P, B p=0
  · have hs : survive P B = 1 := prod_eq_one fun p hp => by rw [h p hp,sub_zero]
    rw [hs,one_mul,weightMass]
    have ht (s : Finset ℕ) (hs : s ∈ shortSets P D) : score g s = factor g B s := by
      have ht := mem_powerset.mp (mem_filter.mp hs).1
      exact prod_congr rfl fun p hp => by rw [h p (ht hp),sub_zero]
    rw [sum_congr rfl ht]
  · push Not at h
    obtain ⟨p,hp,h₁⟩ := h
    have h₀ : survive P B = 0 := prod_eq_zero hp (by rw [(hb p hp).resolve_left h₁,sub_self])
    rw [h₀,zero_mul]
    positivity

theorem lower {P : Finset ℕ} (g : ℕ → ℝ) (D : ℕ) (B : ℕ → ℝ)
    (hb : ∀ p ∈ P, 0 ≤ B p ∧ B p ≤ 1) :
    survive P B*(weightMass P g D)^2 ≤ mass P g D B := by
  suffices ∀ S : Finset ℕ, ∀ C : ℕ → ℝ, (∀ p ∈ P, 0 ≤ C p ∧ C p ≤ 1) →
    (∀ p ∈ P, p ∉ S → C p=0 ∨ C p=1) →
      survive P C*(weightMass P g D)^2 ≤ mass P g D C from
    this P B hb (fun _ hp hn => False.elim (hn hp))
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro C _ hh
    exact pure_lower g D C fun p hp => hh p hp (notMem_empty _)
  | @insert q S hq ih =>
    intro C hc hh
    by_cases hp : q ∈ P
    · have hr (x : ℝ) (hx : x=0 ∨ x=1) :
          survive P (changeAt C q x)*(weightMass P g D)^2 ≤ mass P g D (changeAt C q x) := by
        apply ih
        · intro p hp'
          unfold changeAt
          split
          · rcases hx with rfl|rfl <;> simp
          exact hc p hp'
        intro p hp' h'
        by_cases he : p=q
        · simpa [he,changeAt] using hx
        simpa [changeAt,he] using hh p hp' (by simp [he,h'])
      have hf := product_affine P (fun _ b => 1-b) C q (by ring)
      rw [survive,hf,mass_affine P g D C q,add_mul,mul_assoc,mul_assoc (C q)]
      exact add_le_add (mul_le_mul_of_nonneg_left (hr 0 (.inl rfl)) (sub_nonneg.mpr (hc q hp).2))
        (mul_le_mul_of_nonneg_left (hr 1 (.inr rfl)) (hc q hp).1)
    · apply ih C hc
      intro p hp' h'
      exact hh p hp' (mt mem_insert.mp fun h => h.elim (fun he => hp (he ▸ hp')) h')

end
end MooreDensity.Soft

