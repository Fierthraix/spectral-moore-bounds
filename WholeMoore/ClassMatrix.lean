module

public import SharpSpacing

/-!
# Matrices of uniform partitions
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

def unity (I J : Type) : Matrix I J ℤ := of fun _ _ => 1

def slots (g : I → A) : Matrix A I ℤ := of fun i j => if g j = i then 1 else 0

omit [Fintype A] in
theorem slots_right (g : I → A) (hs : Function.Surjective g) :
    ∃ R : Matrix I A ℤ, slots g * R = 1 := by
  choose r hr using hs
  refine ⟨of fun i j => if r j = i then 1 else 0,?_⟩
  ext i j
  simp [Matrix.mul_apply,slots,mul_ite,hr,Matrix.one_apply,eq_comm]

omit [DecidableEq I] [Fintype I] in
theorem slots_gram (g : I → A) (i j : I) :
    ((slots g)ᵀ * slots g) i j = if g i = g j then 1 else 0 := by
  simp [Matrix.mul_apply,slots,Function.swap,eq_comm]

omit [DecidableEq I] [Fintype I] in
theorem slots_total (g : I → A) :
    (slots g)ᵀ * unity A A * slots g = unity I I := by
  have he : (slots g)ᵀ * unity A A = unity I A := by
    ext i j
    simp [Matrix.mul_apply,slots,unity]
  rw [he]
  ext i j
  simp [Matrix.mul_apply,slots,unity]

omit [DecidableEq I] [Fintype A] in
theorem slots_uniform (g : I → A) {a : ℕ}
    (hf : ∀ i, (univ.filter (fun j => g j = i)).card = a) :
    slots g * (slots g)ᵀ = (a:ℤ) • (1 : Matrix A A ℤ) := by
  ext i j
  by_cases e : i=j
  · subst j
    simp [Matrix.mul_apply,slots,show ∀ j, (if g j = i then if g j = i then (1:ℤ) else 0 else 0) = (if g j = i then 1 else 0) by intro j; split <;> simp_all,hf]
  · have ht (x : I) : g x = i → g x ≠ j := by grind
    simp only [Matrix.mul_apply,slots,of_apply,transpose_apply,Matrix.smul_apply,Matrix.one_apply,e,ite_false,
      smul_eq_mul,mul_zero]
    apply sum_eq_zero
    intro x _
    split_ifs <;> simp_all

end
end SharpMoore
