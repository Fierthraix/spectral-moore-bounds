module

public import EucPull
import all DetParam

/-!
# Completing and weighing transformed rows
-/

@[expose] public section
namespace MooreDensity.DetBox.Euclid
noncomputable section


open Finset
variable (l : Path)

def atRow (flip : Bool) (e n : ℤ) (p : ℕ) (r s a b : R p) : ℝ :=
  if flip then w l e n p a b r s else w l e n p r s a b

def value (flip : Bool) (e n : ℤ) (p : ℕ) (r s : R p) (z : R p × R p) (t : R p) : ℝ :=
  let w := seed flip p r s z
  atRow l flip e n p r s (w.1+t*r) (w.2+t*s)

def badIndicator (flip : Bool) (e n : ℤ) (f g : ℕ → ℕ → ℤ) (r s t p : ℕ) : ℝ :=
  value l flip e n p r s (f r s,g r s) t

variable (flip : Bool) (e n : ℤ) (f g : ℕ → ℕ → ℤ)

theorem bad_bit (r s t p : ℕ) (_hp : p.Prime) :
    badIndicator l flip e n f g r s t p = 0 ∨ badIndicator l flip e n f g r s t p = 1 := by
  cases flip <;> simp only [badIndicator,value,atRow,Bool.false_eq_true,↓reduceIte] <;> apply w_bit

theorem bad_period (r s t t' p : ℕ) (_hp : p.Prime) (ht : t ≡ t' [MOD p^2]) :
    badIndicator l flip e n f g r s t p = badIndicator l flip e n f g r s t' p := by
  unfold badIndicator
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr ht]

theorem bad_zero (r s t p : ℕ) (_hp : p.Prime) (u y v x : ℕ) (hd : u*x=v*y+1)
    (hrow : if flip then r=v ∧ s=x ∧ f r s+(t:ℤ)*r=u ∧ g r s+(t:ℤ)*s=y
            else r=u ∧ s=y ∧ f r s+(t:ℤ)*r=v ∧ g r s+(t:ℤ)*s=x)
    (hh : w l e n p u y v x = 0) :
    badIndicator l flip e n f g r s t p = 0 := by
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
    exact hh
  · have hf' := congrArg (fun a : ℤ => (a:R p)) hf
    have hg' := congrArg (fun a : ℤ => (a:R p)) hg
    push_cast at hf' hg'
    have hw : complete true p r s (f r s,g r s) := by
      change (r:R p)*↑(g r s)-↑(f r s)*s= -1
      rw [← hf',← hg'] at hd'
      linear_combination -hd'
    simp only [badIndicator,value,seed,hw,↓reduceIte,atRow,hf',hg']
    exact hh


variable (p : ℕ)
private theorem atRow_zero (r s a b : R p) (h : ¬complete flip p r s (a,b)) :
    atRow l flip e n p r s a b = 0 := by
  cases flip
  · exact keep_det l e n p _ _ _ _ h
  · change ¬(r*b-a*s= -1) at h
    exact keep_det l e n p a b r s (fun hh => h (by rw [← neg_sub,hh]))

theorem value_sum [NeZero p] (r s : R p) (z : R p × R p) :
    (∑ t : R p, value l flip e n p r s z t) =
      ∑ a : R p, ∑ b : R p, atRow l flip e n p r s a b := by
  by_cases he : ∃ w, complete flip p r s w
  · let w := seed flip p r s z
    have hw := det_seed flip p z he
    let F : R p × R p → ℝ := fun q => atRow l flip e n p r s q.1 q.2
    have hh := Fintype.sum_prod_type F
    change _ = ∑ a, ∑ b, F (a,b)
    rw [← hh]
    refine Fintype.sum_of_injective _ (affine_inj flip p hw) _ _ ?_ (fun _ => rfl)
    rintro ⟨a,b⟩ ha
    exact atRow_zero l flip e n p r s a b (fun hab => ha (affine_surj flip p hw hab))
  · have hz (a b : R p) := atRow_zero l flip e n p r s a b (fun hab => he ⟨_, hab⟩)
    simp only [value,hz,sum_const_zero]

theorem bad_sum (f g : ℕ → ℕ → ℤ) (r s : ℕ) [NeZero p] :
    (∑ t ∈ range (p^2),badIndicator l flip e n f g r s t p) =
      ∑ a : R p, ∑ b : R p, atRow l flip e n p r s a b := by
  unfold badIndicator
  rw [range_sum,value_sum]

theorem bad_invariant (f g : ℕ → ℕ → ℤ) (r s r' s' : ℕ) (p : ℕ) (hp : p.Prime)
    (hr : r ≡ r' [MOD p^2]) (hs : s ≡ s' [MOD p^2]) :
    (∑ t ∈ range (p^2),badIndicator l flip e n f g r s t p) =
      ∑ t ∈ range (p^2),badIndicator l flip e n f g r' s' t p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [bad_sum,bad_sum,(ZMod.natCast_eq_natCast_iff _ _ _).mpr hr,
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hs]

theorem bad_mean (flip : Bool) (e n : ℤ) (f g : ℕ → ℕ → ℤ)
    (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2)
    (he : e=1 ∨ e= -1) (hn : n=1 ∨ n= -1) :
    (∑ r ∈ range (p^2),∑ s ∈ range (p^2),∑ t ∈ range (p^2),
      badIndicator l flip e n f g r s t p) = ((p^2:ℕ):ℝ)^3 * badDensity p := by
  let : Fact p.Prime := ⟨hp⟩
  have he' : (e:ZMod p) ≠ 0 := by rcases he with rfl|rfl <;> simp
  have hn' : (n:ZMod p) ≠ 0 := by rcases hn with rfl|rfl <;> simp
  have hrow (r : ℕ) : (∑ s ∈ range (p^2),∑ t ∈ range (p^2),
        badIndicator l flip e n f g r s t p) =
      ∑ s : R p, ∑ a : R p, ∑ b : R p, atRow l flip e n p r s a b := by
    simp only [bad_sum]
    exact range_sum p (fun s => ∑ a : R p, ∑ b : R p, atRow l flip e n p r s a b)
  simp only [hrow]
  rw [range_sum p (fun r => ∑ s : R p, ∑ a : R p, ∑ b : R p,
        atRow l flip e n p r s a b),← weight_sum p e n h2 he' hn']
  rw [← total (weight e n p) l]
  cases flip
  · rfl
  · let F (z w : R p × R p) := Euclid.w l e n p w.1 w.2 z.1 z.2
    have sw : (∑ z, ∑ w, F z w) = ∑ w, ∑ z, F z w := sum_comm
    simp only [Fintype.sum_prod_type] at sw
    exact sw

end
end MooreDensity.DetBox.Euclid

