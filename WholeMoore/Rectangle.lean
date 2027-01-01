module

public import Sift

/-!
# A finite two-level sieve for arbitrarily unbalanced rectangles
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open Finset

variable {P Q : Finset ℕ} {g h : ℕ → ℝ} {D E : ℕ} {B C : ℕ → ℕ → ℕ → ℝ}

def cost (U V D E : ℕ) (H J : ℝ) :=
  (U:ℝ)*V/H/J + 2*(D:ℝ)^6*V/J + 2*(U:ℝ)*D^6*E^4

theorem cost_le (U V D E : ℕ) {a b H J : ℝ} (ha : a ≤ (D:ℝ)^2)
    (hb : b ≤ (E:ℝ)^2) (hb' : 0 ≤ b) (hH : 1 ≤ H) (hJ : 1 ≤ J) :
    ((U:ℝ)*H+a*(2*D^4:ℝ))*V*J + a*(b*((U:ℝ)*(2*D^4*E^2))) ≤
      cost U V D E H J * (H^2*J^2) := by
  have hp : 0 < H := by linarith
  have hq : 0 < J := by linarith
  have he : cost U V D E H J * (H^2*J^2) =
      U*H*V*J + (2*(D:ℝ)^6*V*J)*H^2 + (2*(U:ℝ)*D^6*E^4)*(H^2*J^2) := by
    unfold cost
    field_simp
  rw [he]
  calc
    _ ≤ ((U:ℝ)*H+(D:ℝ)^2*(2*D^4:ℝ))*V*J +
        (D:ℝ)^2*((E:ℝ)^2*((U:ℝ)*(2*D^4*E^2))) := by gcongr
    _ = U*H*V*J + (2*(D:ℝ)^6*V*J)*1 + (2*(U:ℝ)*D^6*E^4)*1 := by ring
    _ ≤ _ := by
      have h₁ : 1 ≤ H^2 := one_le_pow₀ hH
      have h₂ : 1 ≤ H^2*J^2 := one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ hJ)
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ (by positivity)))
        (mul_le_mul_of_nonneg_left h₂ (by positivity))

theorem term_sift {u v : ℕ} (hB : ∀ p ∈ P, B u v p = 0) :
    ∑ i ∈ pairs P D, term g B i u v = weightMass P g D ^ 2 := by
  rw [term_sum,weightMass]
  have hs (s : Finset ℕ) (h : s ∈ shortSets P D) : factor g (B u v) s = score g s :=
    prod_congr rfl fun p hp => by rw [hB p (mem_powerset.mp (mem_filter.mp h).1 hp),sub_zero]
  rw [sum_congr rfl hs]

theorem per_coprime (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ p ∈ Q, Nat.Prime p)
    (hPQ : Disjoint P Q) {i j : PairIndex} (hi : i ∈ pairs P D) (hj : j ∈ pairs Q E) :
    (per 2 i).Coprime (per 1 j) := by
  refine Nat.coprime_prod_left_iff.mpr fun p hpi => Nat.coprime_prod_right_iff.mpr fun q hqj => ?_
  have h₁ := support_sub hi hpi
  have h₂ := support_sub hj hqj
  exact (((Nat.coprime_primes (hp p h₁) (hq q h₂)).mpr
    (show p ≠ q by rintro rfl;exact disjoint_left.mp hPQ h₁ h₂)).pow_left _).pow_right _

theorem rectangle_bound (U V : ℕ) (S : Finset (ℕ × ℕ))
    (hA : Small P g B) (hB : Large Q h C) (hPQ : Disjoint P Q)
    (hD : 1 ≤ D) (hE : 1 ≤ E)
    (hs : ∀ w ∈ S, w.1 < U ∧ w.2 < V ∧
      (∀ p ∈ P, B w.1 w.2 p = 0) ∧ (∀ p ∈ Q, C w.1 w.2 p = 0)) :
    (S.card:ℝ) ≤ cost U V D E (weightMass P g D) (weightMass Q h E) := by
  let H := weightMass P g D
  let J := weightMass Q h E
  have hH : 1 ≤ H := weightMass_ge_one hD hA.bound
  have hJ : 1 ≤ J := weightMass_ge_one hE hB.bound
  let f (w : ℕ × ℕ) := (∑ i ∈ pairs P D, term g B i w.1 w.2) *
    (∑ j ∈ pairs Q E, term h C j w.1 w.2)
  have he (w : ℕ × ℕ) (hw : w ∈ S) : f w = H^2*J^2 := by
    obtain ⟨_,_,h₁,h₂⟩ := hs w hw
    exact congrArg₂ (· * ·) (term_sift h₁) (term_sift h₂)
  have hinc : S ⊆ range U ×ˢ range V := by
    intro w hw
    exact mem_product.mpr ⟨mem_range.mpr (hs w hw).1,mem_range.mpr (hs w hw).2.1⟩
  have hnn (w : ℕ × ℕ) : 0 ≤ f w := by
    unfold f
    rw [term_sum,term_sum]
    positivity
  have ha : ((pairs P D).card:ℝ) ≤ (D:ℝ)^2 := by
    rw [pairs,card_product,sq,Nat.cast_mul]
    have : ((shortSets P D).card:ℝ) ≤ D := by exact_mod_cast shortSets_card hA.prime
    gcongr
  have hb : ((pairs Q E).card:ℝ) ≤ (E:ℝ)^2 := by
    rw [pairs,card_product,sq,Nat.cast_mul]
    have : ((shortSets Q E).card:ℝ) ≤ E := by exact_mod_cast shortSets_card hB.prime
    gcongr
  have hj := join_avg U V (pairs P D) (pairs Q E) (term g B) (term h C)
    (termMean g) (termMean h) (per 2) (per 1) (D^4) (E^2)
    (fun _ hi => hA.control hi) (fun _ hj => hB.control hj)
    (fun _ hi _ hj => per_coprime hA.prime hB.prime hPQ hi hj)
  rw [termMean_sum,termMean_sum,Nat.cast_pow,Nat.cast_pow] at hj
  have hh := sum_le_sum_of_subset_of_nonneg (f:=f) hinc (fun w _ _ => hnn w)
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,sum_product] at hh
  have hp : 0 < H := by linarith
  have hq : 0 < J := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < H^2*J^2 by positivity)
  exact (hh.trans hj).trans (cost_le U V D E ha hb (by positivity) hH hJ)

end
end MooreDensity

