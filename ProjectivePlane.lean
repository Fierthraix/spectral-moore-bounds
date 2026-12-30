module

public import AffinePlaneBound

/-!
# An explicit projective completion of the affine example
-/

@[expose] public section
namespace ProjectiveMoore
noncomputable section
open Finset SimpleGraph Matrix MooreGap Sum AffineMoore

variable {K : Type} [Field K]

abbrev Pt (K : Type) := (K × K) ⊕ (K ⊕ Unit)
abbrev Both (K : Type) := Pt K ⊕ Pt K

def hit : Pt K → Pt K → Prop
  | inl (x,y), inl (a,b) => y+b = x*a
  | inl (x,_), inr (inl a) => x = a
  | inr (inl a), inl (x,_) => x = a
  | inr (inr _), inr (inl _) => True
  | inr (inl _), inr (inr _) => True
  | inr (inr _), inr (inr _) => True
  | _, _ => False

theorem hit_swap (i j : Pt K) : hit i j → hit j i := by
  rcases i with ⟨x,y⟩|a|t <;> rcases j with ⟨b,c⟩|b|w <;> simp [hit,add_comm,mul_comm]

def graph (K : Type) [Field K] : SimpleGraph (Both K) where
  Adj v w := match v,w with
    | inl i,inr j => hit i j
    | inr i,inl j => hit i j
    | _,_ => False
  symm := by
    constructor
    rintro (i|i) (j|j) <;> first | exact hit_swap _ _ | simp
  loopless := by constructor; rintro (i|i) <;> simp

theorem link {i j : Pt K} (h : hit i j) :
    (graph K).Reachable (inl i) (inr j) :=
  (show (graph K).Adj (inl i) (inr j) from h).reachable

theorem joined (K : Type) [Field K] : (graph K).Connected := by
  let pole : Pt K := inr (inr ())
  let par : K → Pt K := fun x => inr (inl x)
  let P : Both K → Prop := (graph K).Reachable (inl pole)
  have right_par (x : K) : P (inr (par x)) := link (by trivial : hit pole (par x))
  have left (x y : K) : P (inl (inl (x,y))) :=
    (right_par x).trans (link (show hit (inl (x,y)) (par x) from rfl)).symm
  have right (x y : K) : P (inr (inl (x,y))) :=
    (left 0 (-y)).trans (link (by simp [hit]))
  have left_par (x : K) : P (inl (par x)) :=
    (right x 0).trans (link (show hit (par x) (inl (x,0)) from rfl)).symm
  have all (u : Both K) : P u := by
    rcases u with (⟨x,y⟩|x|⟨⟩) | (⟨x,y⟩|x|⟨⟩)
    · exact left x y
    · exact left_par x
    · exact SimpleGraph.Reachable.rfl
    · exact right x y
    · exact right_par x
    · exact (left_par 0).trans (link (show hit (par 0) pole from trivial))
  exact (SimpleGraph.connected_iff _).mpr ⟨fun i j => (all i).symm.trans (all j),inferInstance⟩

variable [Fintype K]

def T (f : Pt K → ℝ) : Pt K → ℝ
  | inl (x,y) => step (fun a b => f (inl (a,b))) x y + f (inr (inl x))
  | inr (inl x) => (∑ y, f (inl (x,y))) + f (inr (inr ()))
  | inr (inr _) => (∑ x, f (inr (inl x))) + f (inr (inr ()))

omit [Field K] in
theorem total (f : Pt K → ℝ) :
    ∑ i, f i = (∑ x, ∑ y, f (inl (x,y))) + (∑ x, f (inr (inl x))) + f (inr (inr ())) := by
  simp [Pt,Fintype.sum_sum_type,Fintype.sum_prod_type,add_assoc]

theorem T_square (f : Pt K → ℝ) (i : Pt K) :
    T (T f) i = Fintype.card K * f i + ∑ j, f j := by
  rw [total]
  rcases i with ⟨x,y⟩|x|⟨⟩
  · have h := twice (fun a b => f (inl (a,b))) x y
    simp only [step] at h
    simp only [T,step,sum_add_distrib]
    linarith only [h]
  · simp only [T,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    rw [fiber (fun a b => f (inl (a,b))) x]
    ring
  · simp only [T,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    ring

theorem T_total (f : Pt K → ℝ) :
    ∑ i, T f i = ((Fintype.card K:ℝ)+1) * ∑ j, f j := by
  rw [total,total f]
  simp only [T,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  simp_rw [fiber (fun a b => f (inl (a,b)))]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  ring

theorem T_hom (f : Pt K → ℝ) (m : ℝ) (i : Pt K) :
    T (m • f) i = m * T f i := by
  rcases i with ⟨x,y⟩|x|⟨⟩ <;>
    simp [T,step,mul_add,mul_sum]

open scoped Classical in
theorem T_formula (f : Pt K → ℝ) (i : Pt K) :
    ∑ j, (if hit i j then f j else 0) = T f i := by
  rw [total]
  rcases i with ⟨x,y⟩|x|⟨⟩
  · simp [hit,T,step,← eq_sub_iff_add_eq',eq_comm]
    rw [sum_eq_single x]
    · simp
    · intro j _ e
      simp [Ne.symm e]
    · simp
  · simp [hit,T]
    rw [sum_eq_single x]
    · simp
    · intro j _ e
      simp [e]
    · simp
  · simp [hit,T]

variable [DecidableRel (graph K).Adj]

theorem block_left (v : Both K → ℝ) (i : Pt K) :
    ((graph K).adjMatrix ℝ *ᵥ v) (inl i) = T (fun j => v (inr j)) i := by
  classical
  rw [mulVec,dotProduct,Fintype.sum_sum_type,← T_formula]
  have e (j : Pt K) : (graph K).adjMatrix ℝ (inl i) (inl j) * v (inl j) = 0 := by
    rw [adjMatrix_apply,ite_eq_right (by intro h; contradiction),zero_mul]
  simp only [e,sum_const_zero,zero_add]
  apply sum_congr rfl
  intro j _
  rw [adjMatrix_apply]
  by_cases h : hit i j
  · rw [ite_eq_left h,ite_eq_left (show (graph K).Adj (inl i) (inr j) from h),one_mul]
  · rw [ite_eq_right h,ite_eq_right (show ¬ (graph K).Adj (inl i) (inr j) from h),zero_mul]

theorem block_right (v : Both K → ℝ) (i : Pt K) :
    ((graph K).adjMatrix ℝ *ᵥ v) (inr i) = T (fun j => v (inl j)) i := by
  classical
  rw [mulVec,dotProduct,Fintype.sum_sum_type,← T_formula]
  have e (j : Pt K) : (graph K).adjMatrix ℝ (inr i) (inr j) * v (inr j) = 0 := by
    rw [adjMatrix_apply,ite_eq_right (by intro h; contradiction),zero_mul]
  simp only [e,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro j _
  rw [adjMatrix_apply]
  by_cases h : hit i j
  · rw [ite_eq_left h,ite_eq_left (show (graph K).Adj (inr i) (inl j) from h),one_mul]
  · rw [ite_eq_right h,ite_eq_right (show ¬ (graph K).Adj (inr i) (inl j) from h),zero_mul]

omit [DecidableRel (graph K).Adj] in
theorem T_one (i : Pt K) :
    T (fun _ => 1) i = Fintype.card K + (1:ℝ) := by
  rcases i with ⟨x,y⟩|x|u <;> simp [T,step]

theorem graph_regular : (graph K).IsRegularOfDegree (Fintype.card K + 1) := by
  rintro (i|i)
  · have h := block_left (fun _ => 1) i
    rw [adjMatrix_mulVec_apply,T_one] at h
    simp at h
    exact_mod_cast h
  · have h := block_right (fun _ => 1) i
    rw [adjMatrix_mulVec_apply,T_one] at h
    simp at h
    exact_mod_cast h

omit [DecidableRel (graph K).Adj] in
theorem no_high (f g : Pt K → ℝ) (m : ℝ) (hm : Real.sqrt (Fintype.card K) < m)
    (h0 : (∑ x, f x) + (∑ x, g x) = 0)
    (hf : T g = m • f) (hg : T f = m • g) (i : Pt K) :
    f i = 0 := by
  have hp := lt_of_le_of_lt (Real.sqrt_nonneg _) hm
  have he := T_total g
  rw [hf] at he
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum] at he
  have ht : (m+(Fintype.card K+1:ℝ))*(∑ x, f x) = 0 := by
    linear_combination he + (Fintype.card K+1:ℝ)*h0
  have hz := (mul_eq_zero.mp ht).resolve_left (by positivity)
  have he' := T_square f i
  rw [hg,T_hom,hf,Pi.smul_apply,smul_eq_mul,hz,add_zero,← mul_assoc,← sq] at he'
  have hnm : (Fintype.card K : ℝ) < m^2 := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card K)),Real.sqrt_nonneg (Fintype.card K)]
  exact (mul_eq_mul_right_iff.mp he').resolve_left hnm.ne'

theorem graph_spectrum :
    SecondAtMost ((graph K).adjMatrix ℝ) (Real.sqrt (Fintype.card K)) := by
  intro v m hv hz he
  let f := fun i => v (inl i)
  let g := fun i => v (inr i)
  rw [Fintype.sum_sum_type] at hz
  have hf : T g = m • f := funext (fun i => (block_left v i).symm.trans (congrFun he _))
  have hg : T f = m • g := funext (fun i => (block_right v i).symm.trans (congrFun he _))
  by_contra! hm
  apply hv
  funext u
  rcases u with i|i
  · exact no_high f g m hm hz hf hg i
  · exact no_high g f m hm ((add_comm _ _).trans hz) hg hf i

end
end ProjectiveMoore
