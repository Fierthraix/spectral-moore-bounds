module

public import DetDefs
import Mathlib.Tactic.LinearCombination

/-! Enumerating the completions of a base row over ℤ/p²ℤ by one parameter. -/

@[expose] public section

namespace MooreDensity.DetBox

open Finset

variable (flip : Bool) (e n : ℤ) (p : ℕ)

theorem range_sum [NeZero p] (F : R p → ℝ) :
    (∑ t ∈ range (p^2), F t) = ∑ t, F t := by
  apply sum_bij (fun (t : ℕ) _ => (t:R p)) (fun _ _ => mem_univ _)
  · intro a ha b hb h
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  · intro a _
    exact ⟨a.val,mem_range.mpr (ZMod.val_lt a),ZMod.natCast_zmod_val a⟩
  · exact fun _ _ => rfl

private theorem atRow_zero (r s a b : R p) (h : ¬complete flip p r s (a,b)) :
    atRow flip e n p r s a b = 0 := by
  cases flip
  · simp only [atRow,Bool.false_eq_true,↓reduceIte,weight]
    exact ite_eq_right (fun hw => h hw.1)
  · change ¬(r*b-a*s= -1) at h
    unfold atRow
    simp only [↓reduceIte, weight]
    exact ite_eq_right fun hw => h (by rw [← neg_sub,hw.1])

private theorem det_seed {r s : R p} (z : R p × R p)
    (he : ∃ w, complete flip p r s w) :
    complete flip p r s (seed flip p r s z) := by
  unfold seed
  split
  · assumption
  ·
    exact Classical.choose_spec he

private theorem affine_inj {r s a b : R p} (h : complete flip p r s (a,b)) :
    Function.Injective (fun t : R p => (a+t*r,b+t*s)) := by
  change r*b-a*s = target flip p at h
  intro i j he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have H : (i-j)*(target flip p) = 0 := by
    rw [← h]
    linear_combination b*h₁-a*h₂
  cases flip <;> simp [target,sub_eq_zero] at H <;> first | exact H | exact H.symm

private theorem affine_surj {r s a b v x : R p} (h : complete flip p r s (a,b))
    (h' : complete flip p r s (v,x)) :
    (v,x) ∈ Set.range (fun t : R p => (a+t*r,b+t*s)) := by
  let d := target flip p
  change r*b-a*s = d at h
  change r*x-v*s = d at h'
  have hd : d*d=1 := by cases flip <;> simp [d,target]
  refine ⟨d*(b*v-a*x),Prod.ext ?_ ?_⟩
  · change a+d*(b*v-a*x)*r = v
    linear_combination (v*d)*h-(a*d)*h'+(v-a)*hd
  · change b+d*(b*v-a*x)*s = x
    linear_combination (x*d)*h-(b*d)*h'+(x-b)*hd

theorem value_sum [NeZero p] (r s : R p) (z : R p × R p) :
    (∑ t : R p, value flip e n p r s z t) =
      ∑ a : R p, ∑ b : R p, atRow flip e n p r s a b := by
  by_cases he : ∃ w, complete flip p r s w
  · let w := seed flip p r s z
    have hw := det_seed flip p z he
    let F : R p × R p → ℝ := fun q => atRow flip e n p r s q.1 q.2
    have hh := Fintype.sum_prod_type F
    change _ = ∑ a, ∑ b, F (a,b)
    rw [← hh]
    refine Fintype.sum_of_injective _ (affine_inj flip p hw) _ _ ?_ (fun _ => rfl)
    rintro ⟨a,b⟩ ha
    exact atRow_zero flip e n p r s a b (fun hab => ha (affine_surj flip p hw hab))
  · have hz (a b : R p) := atRow_zero flip e n p r s a b (fun hab => he ⟨_, hab⟩)
    simp only [value,hz,sum_const_zero]

theorem bad_sum (f g : ℕ → ℕ → ℤ) (r s : ℕ) [NeZero p] :
    (∑ t ∈ range (p^2),badIndicator flip e n f g r s t p) =
      ∑ a : R p, ∑ b : R p, atRow flip e n p r s a b := by
  unfold badIndicator
  rw [range_sum,value_sum]

theorem bad_invariant (f g : ℕ → ℕ → ℤ) (r s r' s' : ℕ) (p : ℕ) (hp : p.Prime)
    (hr : r ≡ r' [MOD p^2]) (hs : s ≡ s' [MOD p^2]) :
    (∑ t ∈ range (p^2),badIndicator flip e n f g r s t p) =
      ∑ t ∈ range (p^2),badIndicator flip e n f g r' s' t p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [bad_sum,bad_sum,(ZMod.natCast_eq_natCast_iff _ _ _).mpr hr,
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hs]

end MooreDensity.DetBox
