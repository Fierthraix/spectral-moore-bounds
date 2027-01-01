module

public import LogFree
import all DetDefs

/-!
# Transport of the local obstruction through integer row operations
-/

@[expose] public section
namespace MooreDensity.DetBox.Euclid
noncomputable section


open Finset

abbrev Path := List (Bool × ℕ)

def pull {A B : Type} [Semiring A] (F : A → A → A → A → B) (l : Path) :
    A → A → A → A → B :=
  l.foldr (fun z G u y v x => if z.1 then G (u+z.2*v) (y+z.2*x) v x
    else G u y (v+z.2*u) (x+z.2*y)) F

section
variable {A B : Type} [Semiring A] (F : A → A → A → A → B)
lemma pull_nil (u y v x : A) : pull F [] u y v x = F u y v x := rfl
lemma pull_left (t : ℕ) (l : Path) (u y v x : A) :
    pull F ((false,t)::l) u y v x = pull F l u y (v+t*u) (x+t*y) := rfl
lemma pull_right (t : ℕ) (l : Path) (u y v x : A) :
    pull F ((true,t)::l) u y v x = pull F l (u+t*v) (y+t*x) v x := rfl
end

theorem total {A : Type} [CommRing A] [Fintype A] (F : A → A → A → A → ℝ)
    (l : Path) :
    (∑ u, ∑ y, ∑ v, ∑ x, pull F l u y v x) = ∑ u, ∑ y, ∑ v, ∑ x, F u y v x := by
  induction l with
  | nil => simp [pull_nil]
  | cons head l ih =>
    rw [← ih]
    rcases head with ⟨_|_,t⟩
    · simp only [pull_left]
      refine sum_congr rfl fun u _ => sum_congr rfl fun y _ => ?_
      refine Fintype.sum_equiv (Equiv.addRight ((t:A)*u)) _ _ fun v => ?_
      exact Fintype.sum_equiv (Equiv.addRight ((t:A)*y)) _ _ (fun x => rfl)
    · let G (u v : A × A) := pull F l u.1 u.2 v.1 v.2
      have h : (∑ u : A × A, ∑ v : A × A, G (u.1+t*v.1,u.2+t*v.2) v) =
          ∑ u, ∑ v, G u v := by
        rw [sum_comm,sum_comm (f:=G)]
        exact sum_congr rfl fun v _ =>
          Fintype.sum_equiv (Equiv.addRight ((t:A)*v.1,(t:A)*v.2)) _ _ (fun _ => rfl)
      simp only [Fintype.sum_prod_type,G] at h
      exact h

variable (l : Path) (e n : ℤ) (p : ℕ)
def w (l : Path) (e n : ℤ) (p : ℕ) : R p → R p → R p → R p → ℝ := pull (weight e n p) l

theorem keep_det (u y v x : R p) (hd : u*x-v*y ≠ 1) :
    w l e n p u y v x = 0 := by
  unfold w
  induction l generalizing u y v x with
  | nil => simp [pull_nil,weight,hd]
  | cons head l ih =>
    rcases head with ⟨_|_,t⟩ <;> (first | rw [pull_left] | rw [pull_right]) <;> apply ih <;> intro hh <;> apply hd <;> linear_combination hh

theorem w_bit (u y v x : R p) :
    w l e n p u y v x = 0 ∨ w l e n p u y v x = 1 := by
  unfold w
  induction l generalizing u y v x with
  | nil => rw [pull_nil]; unfold weight; split <;> simp
  | cons head l ih =>
    rcases head with ⟨_|_,t⟩ <;> (first | rw [pull_left] | rw [pull_right]) <;> apply ih

def works (e n : ℤ) (k u y v x : ℕ) : Prop :=
  ∃ a b, Grid k a b u y v x ∧ signA k a b = e ∧ signB b = n

theorem pulled {k u y v x : ℕ} [Fact p.Prime] (hg : pull (works e n k) l u y v x) :
    w l e n p u y v x = 0 := by
  unfold w
  induction l generalizing u y v x with
  | nil =>
    rw [pull_nil] at hg ⊢
    obtain ⟨a,b,h,rfl,rfl⟩ := hg
    exact weight_zero _ _ _ _ _ _ _ (h.first p) (h.second p) (h.third p)
  | cons head l ih =>
    rcases head with ⟨_|_,t⟩ <;> (first | rw [pull_left] at hg ⊢ | rw [pull_right] at hg ⊢) <;>
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_id] using ih hg

end
end MooreDensity.DetBox.Euclid

