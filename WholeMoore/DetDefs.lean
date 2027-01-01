module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The three forbidden cells on determinant-one matrices

The rows are (u,y) and (v,x). Either one can be chosen as the base.
Where a proposed seed does not give determinant one, complete the base
row locally if possible. The test is zero if there is no completion.
-/

@[expose] public section

noncomputable section
namespace MooreDensity.DetBox
open scoped Classical

abbrev R (p : ℕ) := ZMod (p^2)

def reduce (p : ℕ) : R p →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) _

def exactP (p : ℕ) (a : R p) := reduce p a = 0 ∧ a ≠ 0

def fails (e n : ℤ) (p : ℕ) (u y x : R p) : Prop :=
  (exactP p u ∧ ¬IsSquare (-(n:ZMod p)*reduce p x*reduce p y)) ∨
  (exactP p x ∧ ¬IsSquare ((e:ZMod p)*reduce p y*(reduce p u+reduce p y))) ∨
  (exactP p (u+y) ∧ ¬IsSquare (-(e:ZMod p)*reduce p x*reduce p y))

def weight (e n : ℤ) (p : ℕ) (u y v x : R p) : ℝ :=
  if u*x-v*y = 1 ∧ fails e n p u y x then 1 else 0

def target (flip : Bool) (p : ℕ) : R p := if flip then -1 else 1

def complete (flip : Bool) (p : ℕ) (r s : R p) (z : R p × R p) : Prop :=
  r*z.2-z.1*s = target flip p

def seed (flip : Bool) (p : ℕ) (r s : R p) (z : R p × R p) : R p × R p :=
  if complete flip p r s z then z
  else if h : ∃ w, complete flip p r s w then Classical.choose h else (0,0)

def atRow (flip : Bool) (e n : ℤ) (p : ℕ) (r s a b : R p) : ℝ :=
  if flip then weight e n p a b r s else weight e n p r s a b

def value (flip : Bool) (e n : ℤ) (p : ℕ) (r s : R p) (z : R p × R p) (t : R p) : ℝ :=
  let w := seed flip p r s z
  atRow flip e n p r s (w.1+t*r) (w.2+t*s)

def badIndicator (flip : Bool) (e n : ℤ) (f g : ℕ → ℕ → ℤ) (r s t p : ℕ) : ℝ :=
  value flip e n p r s (f r s,g r s) t

def badDensity (p : ℕ) : ℝ := 3*((p:ℝ)-1)^3/(2*(p:ℝ)^4)

variable (flip : Bool) (e n : ℤ) (f g : ℕ → ℕ → ℤ)

theorem bad_bit (r s t p : ℕ) (_hp : p.Prime) :
    badIndicator flip e n f g r s t p = 0 ∨ badIndicator flip e n f g r s t p = 1 := by
  cases flip <;> simp only [badIndicator,value,atRow,Bool.false_eq_true,↓reduceIte] <;> unfold weight
  all_goals split <;> simp

theorem bad_period (r s t t' p : ℕ) (_hp : p.Prime) (ht : t ≡ t' [MOD p^2]) :
    badIndicator flip e n f g r s t p = badIndicator flip e n f g r s t' p := by
  unfold badIndicator
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr ht]

private theorem weight_zero (p u y v x : ℕ)
    (h1 : p ∣ u → ¬p^2 ∣ u → IsSquare (-(n:ZMod p)*x*y))
    (h2 : p ∣ x → ¬p^2 ∣ x → IsSquare ((e:ZMod p)*y*((u:ZMod p)+y)))
    (h3 : p ∣ u+y → ¬p^2 ∣ u+y → IsSquare (-(e:ZMod p)*x*y)) :
    weight e n p u y v x = 0 := by
  unfold weight
  apply ite_eq_right
  rintro ⟨_,hw⟩
  have hh (a : ℕ) : exactP p a ↔ p ∣ a ∧ ¬p^2 ∣ a := by
    rw [exactP,map_natCast,ne_eq,ZMod.natCast_eq_zero_iff,ZMod.natCast_eq_zero_iff]
  simp only [fails,← Nat.cast_add,hh,map_natCast] at hw
  rcases hw with ⟨⟨h,h'⟩,h''⟩|⟨⟨h,h'⟩,h''⟩|⟨⟨h,h'⟩,h''⟩
  · exact h'' (h1 h h')
  · exact h'' (by rw [Nat.cast_add]; exact h2 h h')
  · exact h'' (h3 h h')

theorem bad_zero (r s t p : ℕ) (_hp : p.Prime) (u y v x : ℕ) (hd : u*x=v*y+1)
    (hrow : if flip then r=v ∧ s=x ∧ f r s+(t:ℤ)*r=u ∧ g r s+(t:ℤ)*s=y
            else r=u ∧ s=y ∧ f r s+(t:ℤ)*r=v ∧ g r s+(t:ℤ)*s=x)
    (h1 : p ∣ u → ¬p^2 ∣ u → IsSquare (-(n:ZMod p)*x*y))
    (h2 : p ∣ x → ¬p^2 ∣ x → IsSquare ((e:ZMod p)*y*((u:ZMod p)+y)))
    (h3 : p ∣ u+y → ¬p^2 ∣ u+y → IsSquare (-(e:ZMod p)*x*y)) :
    badIndicator flip e n f g r s t p = 0 := by
  have hd' : (u:R p)*x=v*y+1 := by rw [← Nat.cast_mul,hd,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrow <;>
    obtain ⟨rfl,rfl,hf,hg⟩ := hrow
  · have hf' := congrArg (fun a : ℤ => (a:R p)) hf
    have hg' := congrArg (fun a : ℤ => (a:R p)) hg
    push_cast at hf' hg'
    have hw : complete false p r s (f r s,g r s) := by
      change (r:R p)*↑(g r s)-↑(f r s)*s=1
      rw [← hf',← hg'] at hd'
      linear_combination hd'
    simp only [badIndicator,value,seed,hw,↓reduceIte,atRow,Bool.false_eq_true,hf',hg']
    exact weight_zero e n p r s v x h1 h2 h3
  · have hf' := congrArg (fun a : ℤ => (a:R p)) hf
    have hg' := congrArg (fun a : ℤ => (a:R p)) hg
    push_cast at hf' hg'
    have hw : complete true p r s (f r s,g r s) := by
      change (r:R p)*↑(g r s)-↑(f r s)*s= -1
      rw [← hf',← hg'] at hd'
      linear_combination -hd'
    simp only [badIndicator,value,seed,hw,↓reduceIte,atRow,hf',hg']
    exact weight_zero e n p u y r s h1 h2 h3

end MooreDensity.DetBox
