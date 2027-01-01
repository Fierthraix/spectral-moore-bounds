module

public import Orthogonal
import all Orthogonal

/-!
# Orthogonality on a box with periodic conditional counts
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open Finset

private theorem bit_sum_eq (s t : Finset ℕ) (p d : ℕ) (g : ℝ)
    (B C : ℕ → ℝ) (hb : ∀ j, B j=0 ∨ B j=1) (hc : ∀ j, C j=0 ∨ C j=1)
    (he : (∑ j ∈ range d, B j) = ∑ j ∈ range d, C j) :
    (∑ j ∈ range d, term s t p g (B j)) = ∑ j ∈ range d, term s t p g (C j) := by
  let f := term s t p g
  have h (F : ℕ → ℝ) (hF : ∀ j, F j=0 ∨ F j=1) (j : ℕ) :
      term s t p g (F j) = f 0 + F j * (f 1 - f 0) := by
    change f (F j) = _
    rcases hF j with h|h <;> rw [h] <;> ring
  simp only [h B hb,h C hc,sum_add_distrib,← sum_mul,he]

/-- Periodic in the last coordinate. Only its conditional sums must be
periodic in the first two, so integer row representatives may be arbitrary. -/
structure Triple (P : Finset ℕ) (g : ℕ → ℝ) (B : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  bound : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1/2
  bit : ∀ p ∈ P, ∀ u v w, B u v w p=0 ∨ B u v w p=1
  last : ∀ p ∈ P, ∀ u v w w', w ≡ w' [MOD p^2] → B u v w p = B u v w' p
  inv : ∀ p ∈ P, ∀ u v u' v', u ≡ u' [MOD p^2] → v ≡ v' [MOD p^2] →
    (∑ w ∈ range (p^2), B u v w p) = ∑ w ∈ range (p^2), B u' v' w p
  mean : ∀ p ∈ P, (∑ u ∈ range (p^2), ∑ v ∈ range (p^2), ∑ w ∈ range (p^2), B u v w p) =
    ((↑(p^2:ℕ):ℝ)^3 * g p)

variable {P : Finset ℕ} {g : ℕ → ℝ} {B : ℕ → ℕ → ℕ → ℕ → ℝ}

theorem Triple.moment (h : Triple P g B) (s t : Finset ℕ) (hs : s ∪ t ⊆ P) :
    let N := ∏ p ∈ s ∪ t, p^2
    let S (u v : ℕ) := ∑ w ∈ range N, factor g (B u v w) s * factor g (B u v w) t
    (∀ u v u' v', u ≡ u' [MOD N] → v ≡ v' [MOD N] → S u v = S u' v') ∧
    (∑ u ∈ range N, ∑ v ∈ range N, S u v) =
      (N:ℝ)^3 * (if s=t then score g s else 0) := by
  intro N S
  let n (p : ℕ) := p^2
  let f (u v w p : ℕ) := term s t p (g p) (B u v w p)
  let F (u v p : ℕ) := ∑ w ∈ range (n p), f u v w p
  have hpos (p) (hp : p ∈ s ∪ t) : 0 < n p := pow_pos (h.prime p (hs hp)).pos _
  have hcop (p) (hp : p ∈ s ∪ t) (r) (hr : r ∈ s ∪ t) (hne : p ≠ r) :
      (n p).Coprime (n r) :=
    (((Nat.coprime_primes (h.prime p (hs hp)) (h.prime r (hs hr))).mpr hne).pow_left _).pow_right _
  have hF (p) (hp : p ∈ s ∪ t) (u v u' v' : ℕ)
      (hu : u ≡ u' [MOD n p]) (hv : v ≡ v' [MOD n p]) : F u v p = F u' v' p :=
    bit_sum_eq s t p (n p) (g p) (fun w => B u v w p) (fun w => B u' v' w p)
      (h.bit p (hs hp) u v) (h.bit p (hs hp) u' v') (h.inv p (hs hp) _ _ _ _ hu hv)
  have he (u v : ℕ) : S u v = ∏ p ∈ s ∪ t, F u v p := by
    calc
      _ = ∑ w ∈ range N, ∏ p ∈ s ∪ t, f u v w p :=
        sum_congr rfl fun w _ => prod_term s t g (B u v w)
      _ = _ := crt_prod n (f u v) _ hpos hcop (fun p hp w w' hw =>
        congrArg (term s t p (g p)) (h.last p (hs hp) u v w w' hw))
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
        have hm := term_sum s t p hp (range (n p) ×ˢ range (n p) ×ˢ range (n p)) (g p)
          (fun w => B w.1 w.2.1 w.2.2 p) (fun w => h.bit p (hs hp) _ _ _)
          (by simpa only [sum_product,card_product,card_range,Nat.cast_mul,n,pow_succ,pow_zero,
            one_mul,mul_assoc] using h.mean p (hs hp))
        simpa only [F,f,sum_product,card_product,card_range,Nat.cast_mul,pow_succ,pow_zero,
          one_mul,mul_assoc] using hm
      _ = _ := by rw [prod_mul_distrib,prod_moment,prod_pow,← Nat.cast_prod]

end
end MooreDensity

