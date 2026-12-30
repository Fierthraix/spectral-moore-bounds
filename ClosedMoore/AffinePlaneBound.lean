module

public import SharpMoore
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Biaffine incidence graphs attain the square-root bound
-/

@[expose] public section
namespace AffineMoore
noncomputable section
open Finset SimpleGraph Matrix MooreGap Sum

variable {K : Type} [Field K]

abbrev Site (K : Type) := (K × K) ⊕ (K × K)

def incidence (K : Type) [Field K] : SimpleGraph (Site K) where
  Adj v w := match v, w with
    | inl (x,y), inr (a,b) => y+b = x*a
    | inr (a,b), inl (x,y) => y+b = x*a
    | _, _ => False
  symm := by
    constructor
    rintro (⟨x,y⟩|⟨x,y⟩) (⟨a,b⟩|⟨a,b⟩) <;> simp
  loopless := by constructor; rintro (⟨x,y⟩|⟨x,y⟩) <;> simp

theorem line {x y a b : K} (h : x ≠ a) :
    (incidence K).Reachable (inl (x,y)) (inl (a,b)) := by
  let z := (y-b)/(x-a)
  have hz : z * (x-a) = y-b := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  let w : Site K := inr (z,x*z-y)
  have hp : (incidence K).Adj (inl (x,y)) w := by change y+(x*z-y) = x*z; ring
  have hq : (incidence K).Adj w (inl (a,b)) := by change b+(x*z-y) = a*z; linear_combination hz
  exact hp.reachable.trans hq.reachable

theorem connected (K : Type) [Field K] : (incidence K).Connected := by
  have left (x y : K) : (incidence K).Reachable (inl (0,0)) (inl (x,y)) := by
    by_cases e : (0:K) = x
    · exact (line (show (0:K) ≠ 1 by simp) (b := 0)).trans (line (by rw [← e]; simp))
    · exact line e
  have all (v : Site K) : (incidence K).Reachable (inl (0,0)) v := by
    rcases v with ⟨x,y⟩ | ⟨a,b⟩
    · exact left x y
    have he : (incidence K).Adj (inl (0,-b)) (inr (a,b)) := by change -b+b = 0*a; ring
    exact (left 0 (-b)).trans he.reachable
  exact (SimpleGraph.connected_iff _).mpr ⟨fun u v => (all u).symm.trans (all v),inferInstance⟩

variable [Fintype K] [DecidableRel (incidence K).Adj]

def step (f : K → K → ℝ) (x y : K) := ∑ a, f a (x*a-y)

theorem left_sum (v : Site K → ℝ) (x y : K) :
    ((incidence K).adjMatrix ℝ *ᵥ v) (inl (x,y)) = step (fun a b => v (inr (a,b))) x y := by
  rw [adjMatrix_mulVec_apply]
  unfold step
  symm
  refine sum_bij (fun a _ => inr (a,x*a-y)) ?_ ?_ ?_ ?_
  · intro a _
    rw [mem_neighborFinset]
    change y+(x*a-y)=x*a
    ring
  · simp
  · rintro (⟨j,t⟩|⟨a,b⟩) h
    · rw [mem_neighborFinset] at h
      contradiction
    · rw [mem_neighborFinset] at h
      change y+b = x*a at h
      exact ⟨a,mem_univ _,by simp [← h]⟩
  · intro _ _; rfl

theorem right_sum (v : Site K → ℝ) (x y : K) :
    ((incidence K).adjMatrix ℝ *ᵥ v) (inr (x,y)) = step (fun a b => v (inl (a,b))) x y := by
  rw [adjMatrix_mulVec_apply]
  unfold step
  symm
  refine sum_bij (fun a _ => inl (a,x*a-y)) ?_ ?_ ?_ ?_
  · intro a _
    rw [mem_neighborFinset]
    change (x*a-y)+y=a*x
    ring
  · simp
  · rintro (⟨a,b⟩|⟨j,t⟩) h
    · rw [mem_neighborFinset] at h
      change b+y = a*x at h
      exact ⟨a,mem_univ _,by simp [mul_comm x a,← h]⟩
    · rw [mem_neighborFinset] at h
      contradiction
  · intro _ _; rfl

theorem regular : (incidence K).IsRegularOfDegree (Fintype.card K) := by
  rintro (⟨x,y⟩|⟨x,y⟩)
  · have h := left_sum (fun _ => 1) x y
    rw [adjMatrix_mulVec_apply] at h
    simpa [step] using h
  · have h := right_sum (fun _ => 1) x y
    rw [adjMatrix_mulVec_apply] at h
    simpa [step] using h

omit [DecidableRel (incidence K).Adj] in
theorem fiber (f : K → K → ℝ) (x : K) :
    ∑ y, step f x y = ∑ a, ∑ b, f a b := by
  unfold step
  rw [sum_comm]
  exact sum_congr rfl fun a _ => (Equiv.subLeft (x*a)).sum_comp (f a)

omit [DecidableRel (incidence K).Adj] in
theorem twice (f : K → K → ℝ) (x y : K) :
    step (step f) x y = Fintype.card K * f x y + (∑ a, ∑ b, f a b) - ∑ b, f x b := by
  classical
  unfold step
  rw [sum_comm,← sum_erase_add _ _ (mem_univ x)]
  have e (a : K) (ha : a ∈ univ.erase x) :
      ∑ z, f a (z*a-(x*z-y)) = ∑ b, f a b := by
    let p := (Equiv.mulLeft₀ (a-x) (sub_ne_zero.mpr (mem_erase.mp ha).1)).trans
      (Equiv.addRight y)
    rw [← p.sum_comp (f a)]
    refine sum_congr rfl fun z _ => ?_
    change f a _ = f a ((a-x)*z+y)
    congr 1
    ring
  rw [sum_congr rfl e,sum_erase_eq_sub (mem_univ x)]
  simp [mul_comm _ x]
  ring

omit [DecidableRel (incidence K).Adj] in
theorem kill (f g : K → K → ℝ) (m : ℝ) (hm : Real.sqrt (Fintype.card K) < m)
    (h0 : (∑ x, ∑ y, f x y) + (∑ x, ∑ y, g x y) = 0)
    (hf : ∀ x y, step g x y = m * f x y)
    (hg : ∀ x y, step f x y = m * g x y) (x y : K) :
    f x y = 0 := by
  have hp := lt_of_le_of_lt (Real.sqrt_nonneg _) hm
  have e (a : K) : m * ∑ b, f a b = ∑ i, ∑ j, g i j := by
    rw [← fiber g a,mul_sum]
    exact sum_congr rfl fun b _ => (hf a b).symm
  have en := sum_congr (show (univ : Finset K) = univ from rfl) (fun a _ => e a)
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at en
  have hsum : (m+Fintype.card K) * (∑ a, ∑ b, f a b) = 0 := by
    linear_combination en + (Fintype.card K : ℝ)*h0
  have hF := (mul_eq_zero.mp hsum).resolve_left (by positivity)
  have hG : (∑ a, ∑ b, g a b) = 0 := by linarith
  have hx := (mul_eq_zero.mp ((e x).trans hG)).resolve_left hp.ne'
  have he : step (step f) x y = m^2 * f x y := by
    rw [sq,mul_assoc,← hf]
    rw [step,step.eq_def g,mul_sum]
    simp_rw [hg]
  rw [twice,hF,hx,add_zero,sub_zero] at he
  have hnm : (Fintype.card K : ℝ) < m^2 := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card K)),Real.sqrt_nonneg (Fintype.card K)]
  exact (mul_eq_mul_right_iff.mp he).resolve_left hnm.ne

theorem eigen_bound :
    SecondAtMost ((incidence K).adjMatrix ℝ) (Real.sqrt (Fintype.card K)) := by
  intro v m hv hz he
  let f := fun x y : K => v (inl (x,y))
  let g := fun x y : K => v (inr (x,y))
  have h0 : (∑ x, ∑ y, f x y) + (∑ x, ∑ y, g x y) = 0 := by
    simpa only [Fintype.sum_sum_type,Fintype.sum_prod_type] using hz
  have hf (x y : K) : step g x y = m * f x y := by
    exact (left_sum v x y).symm.trans (congrFun he _)
  have hg (x y : K) : step f x y = m * g x y :=
    (right_sum v x y).symm.trans (congrFun he _)
  by_contra! hm
  apply hv
  funext u
  rcases u with ⟨x,y⟩|⟨x,y⟩
  · exact kill f g m hm h0 hf hg x y
  · exact kill g f m hm ((add_comm _ _).trans h0) hg hf x y

end
end AffineMoore
