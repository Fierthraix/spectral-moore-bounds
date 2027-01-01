module

public import SoftMass
import all Orthogonal

/-!
# Orthogonality with fractional exclusions
-/

@[expose] public section
namespace MooreDensity.Soft
noncomputable section


open Finset

private theorem aff_mean {ι : Type} (s t : Finset ℕ) (p : ℕ) (hp : p ∈ s ∪ t)
    (S : Finset ι) (g : ℝ) (B : ι → ℝ) (hg : 0 ≤ g ∧ g ≤ 1/2)
    (hm : ∑ i ∈ S, B i = S.card*g) :
    (∑ i ∈ S, aff s t p g (B i)) = S.card*MooreDensity.moment s t p g := by
  have h : 1-g ≠ 0 := by linarith
  simp only [aff,sum_add_distrib,← sum_mul,sum_sub_distrib,hm,sum_const,nsmul_eq_mul]
  unfold pureTerm MooreDensity.moment
  by_cases hs : p ∈ s
  · by_cases ht : p ∈ t <;> simp only [hs,ht,ite_true,ite_false,true_and] <;> field_simp <;> ring
  have ht := (mem_union.mp hp).resolve_left hs
  simp only [hs,ht,ite_true,ite_false,false_and]
  field_simp
  ring

private theorem aff_eq (s t : Finset ℕ) (p d : ℕ) (g : ℝ)
    (B C : ℕ → ℝ) (he : (∑ j ∈ range d, B j) = ∑ j ∈ range d, C j) :
    (∑ j ∈ range d, aff s t p g (B j)) = ∑ j ∈ range d, aff s t p g (C j) := by
  simp only [aff,sum_add_distrib,← sum_mul,sum_sub_distrib,he]

/-- Periodic in the last coordinate. Only its conditional sums must be
periodic in the first two, so integer row representatives may be arbitrary. -/
structure Triple (P : Finset ℕ) (g : ℕ → ℝ) (B : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  bound : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1/2
  bit : ∀ p ∈ P, ∀ u v w, 0 ≤ B u v w p ∧ B u v w p ≤ 1
  last : ∀ p ∈ P, ∀ u v w w', w ≡ w' [MOD p^2] → B u v w p = B u v w' p
  inv : ∀ p ∈ P, ∀ u v u' v', u ≡ u' [MOD p^2] → v ≡ v' [MOD p^2] →
    (∑ w ∈ range (p^2), B u v w p) = ∑ w ∈ range (p^2), B u' v' w p
  mean : ∀ p ∈ P, (∑ u ∈ range (p^2), ∑ v ∈ range (p^2), ∑ w ∈ range (p^2), B u v w p) =
    ((↑(p^2:ℕ):ℝ)^3 * g p)

variable {P : Finset ℕ} {g : ℕ → ℝ} {B : ℕ → ℕ → ℕ → ℕ → ℝ}

theorem Triple.moment (h : Triple P g B) (s t : Finset ℕ) (hs : s ∪ t ⊆ P) :
    let N := ∏ p ∈ s ∪ t, p^2
    let S (u v : ℕ) := ∑ w ∈ range N, pair g (B u v w) (s,t)
    (∀ u v u' v', u ≡ u' [MOD N] → v ≡ v' [MOD N] → S u v = S u' v') ∧
    (∑ u ∈ range N, ∑ v ∈ range N, S u v) =
      (N:ℝ)^3 * (if s=t then score g s else 0) := by
  intro N S
  let n (p : ℕ) := p^2
  let f (u v w p : ℕ) := aff s t p (g p) (B u v w p)
  let F (u v p : ℕ) := ∑ w ∈ range (n p), f u v w p
  have hpos (p) (hp : p ∈ s ∪ t) : 0 < n p := pow_pos (h.prime p (hs hp)).pos _
  have hcop (p) (hp : p ∈ s ∪ t) (r) (hr : r ∈ s ∪ t) (hne : p ≠ r) :
      (n p).Coprime (n r) :=
    (((Nat.coprime_primes (h.prime p (hs hp)) (h.prime r (hs hr))).mpr hne).pow_left _).pow_right _
  have hF (p) (hp : p ∈ s ∪ t) (u v u' v' : ℕ)
      (hu : u ≡ u' [MOD n p]) (hv : v ≡ v' [MOD n p]) : F u v p = F u' v' p :=
    aff_eq s t p (n p) (g p) (fun w => B u v w p) (fun w => B u' v' w p)
      (h.inv p (hs hp) _ _ _ _ hu hv)
  have he (u v : ℕ) : S u v = ∏ p ∈ s ∪ t, F u v p := by
    calc
      _ = ∑ w ∈ range N, ∏ p ∈ s ∪ t, f u v w p :=
        rfl
      _ = _ := crt_prod n (f u v) _ hpos hcop (fun p hp w w' hw =>
        congrArg (aff s t p (g p)) (h.last p (hs hp) u v w w' hw))
  constructor
  · intro u v u' v' hu hv
    rw [he,he]
    exact prod_congr rfl fun p hp => hF p hp _ _ _ _
      (hu.of_dvd (dvd_prod_of_mem n hp)) (hv.of_dvd (dvd_prod_of_mem n hp))
  · simp only [he]
    calc
      _ = ∏ p ∈ s ∪ t, ∑ u ∈ range (n p), ∑ v ∈ range (n p), F u v p :=
        crt_prod_two n F _ hpos hcop hF
      _ = ∏ p ∈ s ∪ t, (n p : ℝ)^3 * MooreDensity.moment s t p (g p) := by
        apply prod_congr rfl
        intro p hp
        have hm := aff_mean s t p hp (range (n p) ×ˢ range (n p) ×ˢ range (n p)) (g p)
          (fun w => B w.1 w.2.1 w.2.2 p) (h.bound p (hs hp))
          (by simpa only [sum_product,card_product,card_range,Nat.cast_mul,n,pow_succ,pow_zero,
            one_mul,mul_assoc] using h.mean p (hs hp))
        simpa only [F,f,sum_product,card_product,card_range,Nat.cast_mul,pow_succ,pow_zero,
          one_mul,mul_assoc] using hm
      _ = _ := by rw [prod_mul_distrib,prod_moment,prod_pow,← Nat.cast_prod]

end
end MooreDensity.Soft

