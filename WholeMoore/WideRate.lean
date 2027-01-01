module

public import SoftNumbers
public import WideCount
public import Normal
public import FixedLocal

/-!
# The four weighted orientations of the grid
-/

@[expose] public section
namespace MooreDensity.DetBox.Wide
noncomputable section


open Finset
open scoped Classical

def rate (e n : ℤ) (p : ℕ) : ℝ :=
  if h : p.Prime ∧ 11 ≤ p then
    letI : Fact p.Prime := ⟨h.1⟩
    wideDensity e n p
  else 0

theorem shape {e n : ℤ} (he : e=1 ∨ e= -1) (hn : n=1 ∨ n= -1) :
    Soft.Shape (rate e n) := by
  have h (p : ℕ) (hp : p.Prime) (hl : 5 ≤ p) :
      11/(4*(p:ℝ))-20/(p:ℝ)^2 ≤ rate e n p ∧ rate e n p ≤ 3/(p:ℝ) ∧
        0 ≤ rate e n p ∧ rate e n p ≤ 1/2 := by
    let : Fact p.Prime := ⟨hp⟩
    unfold rate
    split
    · exact wideDensity_bounds _ _ _ (by tauto) he hn
    · have hsm : (p:ℝ) ≤ 7 := by
        have h' : p=5 ∨ p=7 := by
          have hn' : ¬(p.Prime ∧ 11 ≤ p) := by assumption
          have h'' : p < 11 := lt_of_not_ge fun h => hn' ⟨hp,h⟩
          interval_cases p <;> first | omega | contradiction
        rcases h' with rfl|rfl <;> norm_num
      have hz : 0 < (p:ℝ) := by positivity
      refine ⟨?_,by positivity,le_rfl,by norm_num⟩
      field_simp
      linarith
  exact ⟨fun p hp hl => ⟨(h p hp hl).2.2.1,(h p hp hl).2.2.2,(h p hp hl).2.1⟩,
    fun p hp hl => (h p hp hl).1⟩

def transpose {α β : Type} (l : Bool) (F : α → α → α → α → β) (r s a b : α) : β :=
  if l then F b s a r else F b a s r

def w (l : Bool) (e n : ℤ) (p : ℕ) (r s a b : R p) : ℝ :=
  if 11 ≤ p then transpose l (wideWeight e n p) r s a b else 0

theorem total {A : Type} [Fintype A] (l : Bool) (F : A → A → A → A → ℝ) :
    (∑ r, ∑ s, ∑ a, ∑ b, transpose l F r s a b) = ∑ r, ∑ s, ∑ a, ∑ b, F r s a b := by
  let P := A × A × A × A
  let flip : P → P := fun z =>
    if l then (z.2.2.2,z.2.1,z.2.2.1,z.1) else (z.2.2.2,z.2.2.1,z.2.1,z.1)
  have h : Function.Involutive flip := by intro z; cases l <;> rfl
  let G : P → ℝ := fun z => F z.1 z.2.1 z.2.2.1 z.2.2.2
  have hs := Equiv.sum_comp (h.toPerm) G
  cases l <;> simpa only [Fintype.sum_prod_type,Function.Involutive.coe_toPerm,flip,
    transpose,G,P,Bool.false_eq_true,↓reduceIte] using hs

theorem w_bit (l : Bool) (e n : ℤ) (p : ℕ) (r s a b : R p) :
    0 ≤ w l e n p r s a b ∧ w l e n p r s a b ≤ 1 := by
  unfold w
  split
  · cases l <;> apply wideWeight_range
  exact ⟨le_rfl,zero_le_one⟩

theorem keep_det (l : Bool) (e n : ℤ) (p : ℕ) (r s a b : R p) (hd : r*b-a*s ≠ 1) :
    w l e n p r s a b = 0 := by
  have h : b*r-a*s ≠ 1 := by rwa [mul_comm b]
  have h' : b*r-s*a ≠ 1 := by rwa [mul_comm s]
  cases l <;> simp [w,transpose,wideWeight,h,h']

theorem w_total (l : Bool) (e n : ℤ) (p : ℕ) [NeZero p] (hp : p.Prime) :
    (∑ r : R p, ∑ s : R p, ∑ a : R p, ∑ b : R p, w l e n p r s a b) =
      ((p^2:ℕ):ℝ)^3*rate e n p := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hl : 11 ≤ p
  · simp only [w,hl,↓reduceIte,total,rate,hp,true_and,wideDensity]
    push_cast
    have hz : 0 < (p:ℝ) := by positivity
    field_simp
  · simp [w,hl,rate]

end
end MooreDensity.DetBox.Wide

