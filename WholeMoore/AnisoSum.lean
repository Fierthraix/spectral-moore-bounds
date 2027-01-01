module

public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Tail summation for the two anisotropic box estimates

On the level 2i+j+l=N let a=min(i,max(j,l)) and b=min(j,l). These are
the two smallest indices, in either order. Both estimates imply the
product majorant (1+a)^(-201/200) (1+b)^(-201/200). Each projection
onto two coordinates is injective on a fixed level. This gives a uniform
tail by ordinary summability on the product of two copies of ℕ.
-/

@[expose] public section

noncomputable section
namespace MooreDensity.DetBox
open Finset Filter
open scoped Topology Classical

/-- The large-index union for the anisotropic boxes, restricted to [1,X]. -/
def anisoTail (A : ℕ → ℕ → ℕ → Finset ℕ) (X M : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun k => ∃ i j l : ℕ, 2*i+j+l ≤ Nat.log 2 X ∧
    ¬((i ≤ M ∧ min j l ≤ M) ∨ max j l ≤ M) ∧ k ∈ A i j l

theorem mem_anisoTail {A : ℕ → ℕ → ℕ → Finset ℕ} {X M k : ℕ} :
    k ∈ anisoTail A X M ↔ k ∈ Icc 1 X ∧ ∃ i j l : ℕ, 2*i+j+l ≤ Nat.log 2 X ∧
      ¬((i ≤ M ∧ min j l ≤ M) ∨ max j l ≤ M) ∧ k ∈ A i j l := mem_filter

private def factor (n : ℕ) : ℝ := 1 / (1+(n:ℝ))^(201/200:ℝ)

private theorem f_nonneg (n : ℕ) : 0 ≤ factor n := by unfold factor; positivity

private theorem pair_summable : Summable (fun x : ℕ × ℕ => factor x.1 * factor x.2) := by
  have hs : Summable factor := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 201/200))
    apply h.congr
    intro n
    simp only [factor,Nat.cast_add,Nat.cast_one,add_comm (1:ℝ)]
  exact hs.mul_of_nonneg hs f_nonneg f_nonneg

private def pair (M : ℕ) (x : ℕ × ℕ) : ℝ :=
  if M < max x.1 x.2 then factor x.1 * factor x.2 else 0

private theorem pair_nn (M i j : ℕ) : 0 ≤ pair M (i,j) := by
  unfold pair
  split
  · exact mul_nonneg (f_nonneg _) (f_nonneg _)
  · exact le_rfl

private theorem pair_comm (M i j : ℕ) : pair M (i,j) = pair M (j,i) := by
  simp only [pair,max_comm i j,mul_comm (factor i) (factor j)]

private abbrev Triple := ℕ × ℕ × ℕ

private def Small (M : ℕ) (δ : ℝ) : Prop :=
  ∀ (S : Finset Triple) (f : Triple → ℕ × ℕ), Set.InjOn f ↑S →
    (∑ x ∈ S, pair M (f x)) ≤ δ

private theorem small_tail (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ M : ℕ in atTop, Small M δ := by
  obtain ⟨F,hF⟩ := summable_iff_vanishing_norm.mp pair_summable δ hδ
  obtain ⟨B,hB⟩ := (F.image (fun x => max x.1 x.2)).exists_le
  filter_upwards [eventually_ge_atTop B] with M hM
  intro S f hf
  let T := (S.image f).filter (fun x => M < max x.1 x.2)
  have hd : Disjoint T F := by
    refine disjoint_left.mpr (fun x hx h => ?_)
    have hle : max x.1 x.2 ≤ B := hB _ (mem_image_of_mem _ h)
    exact (not_le_of_gt (mem_filter.mp hx).2) (hle.trans hM)
  have h := hF T hd
  rw [Real.norm_of_nonneg (sum_nonneg (fun _ _ => mul_nonneg (f_nonneg _) (f_nonneg _)))] at h
  rw [← sum_image hf]
  unfold T at h
  rw [sum_filter] at h
  exact h.le

private theorem pair_le (M i j l : ℕ) :
    pair M (min i (max j l),min j l) ≤ pair M (i,j) + pair M (i,l) + pair M (j,l) := by
  have hij := pair_nn M i j
  have hil := pair_nn M i l
  have hjl := pair_nn M j l
  rcases le_total j l with h|h
  · rw [max_eq_right h,min_eq_left h]
    rcases le_total i l with h'|h'
    · rw [min_eq_left h']
      linarith
    · rw [min_eq_right h',pair_comm M l j]
      linarith
  · rw [max_eq_left h,min_eq_right h]
    rcases le_total i j with h'|h'
    · rw [min_eq_left h']
      linarith
    · rw [min_eq_right h']
      linarith

private theorem primary {a b : ℕ} (hab : b ≤ a) :
    (1+(a:ℝ))^(201/200:ℝ) * (1+(b:ℝ))^(201/200:ℝ) ≤ (1+(a:ℝ))^(201/100:ℝ) := by
  convert mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ 1+(b:ℝ))
      (add_le_add_right (Nat.cast_le.mpr hab) 1) (by norm_num : (0:ℝ) ≤ 201/200))
    (by positivity : (0:ℝ) ≤ (1+(a:ℝ))^(201/200:ℝ)) using 1
  rw [← Real.rpow_add (by positivity)]
  norm_num

private theorem secondary {a b : ℕ} (hab : a ≤ b) :
    (1+(a:ℝ))^(201/200:ℝ) * (1+(b:ℝ))^(201/200:ℝ) ≤
      (1+(a:ℝ))^(201/100-63/50:ℝ) * (1+(b:ℝ))^(63/50:ℝ) := by
  have h : (1+(a:ℝ))^(51/200:ℝ) ≤ (1+(b:ℝ))^(51/200:ℝ) :=
    Real.rpow_le_rpow (by positivity) (add_le_add_right (Nat.cast_le.mpr hab) 1) (by norm_num)
  have e : (201/200:ℝ) = (201/100-63/50) + 51/200 := by norm_num
  have e' : (63/50:ℝ) = 51/200 + 201/200 := by norm_num
  rw [congrArg (fun r : ℝ => (1+(a:ℝ))^r) e, Real.rpow_add (by positivity),
    congrArg (fun r : ℝ => (1+(b:ℝ))^r) e', Real.rpow_add (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)

variable {A : ℕ → ℕ → ℕ → Finset ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hbox : ∀ i j l : ℕ, ((A i j l).card : ℝ) ≤
      C*(2:ℝ)^(2*i+j+l)/(1+((min i (max j l):ℕ):ℝ))^(201/100:ℝ))
    (htwo : ∀ i j l : ℕ, i ≤ min j l → ((A i j l).card : ℝ) ≤
      C*(2:ℝ)^(2*i+j+l)/((1+(i:ℝ))^(201/100-63/50:ℝ)*(1+((min j l:ℕ):ℝ))^(63/50:ℝ)))

include hC hbox htwo in
private theorem pointwise (M i j l : ℕ)
    (hM : ¬((i ≤ M ∧ min j l ≤ M) ∨ max j l ≤ M)) :
    ((A i j l).card : ℝ) ≤
      C*(2:ℝ)^(2*i+j+l)*(pair M (i,j) + pair M (i,l) + pair M (j,l)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_le M i j l) (by positivity))
  have h : M < max (min i (max j l)) (min j l) := by omega
  simp only [pair, h, ↓reduceIte, factor]
  rw [div_mul_div_comm, one_mul, ← mul_div_assoc, mul_one]
  rcases le_total i (min j l) with hle|hge
  · rw [min_eq_left (show i ≤ max j l by omega)]
    exact (htwo i j l hle).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (secondary hle))
  · exact (hbox i j l).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (primary (by omega)))

private def level (M N : ℕ) : Finset Triple :=
  (range (N+1) ×ˢ range (N+1) ×ˢ range (N+1)).filter fun t =>
    2*t.1+t.2.1+t.2.2 = N ∧ ¬((t.1 ≤ M ∧ min t.2.1 t.2.2 ≤ M) ∨ max t.2.1 t.2.2 ≤ M)

private theorem level_eq {M N : ℕ} {t : Triple} (ht : t ∈ level M N) :
    2*t.1+t.2.1+t.2.2 = N := (mem_filter.mp ht).2.1

private def slice (A : ℕ → ℕ → ℕ → Finset ℕ) (M N : ℕ) : Finset ℕ :=
  (level M N).biUnion fun t => A t.1 t.2.1 t.2.2

private theorem level_weight {δ : ℝ} {M : ℕ} (hm : Small M δ) (N : ℕ) :
    (∑ t ∈ level M N, (pair M (t.1,t.2.1) + pair M (t.1,t.2.2) +
      pair M (t.2.1,t.2.2))) ≤ 3*δ := by
  rw [sum_add_distrib,sum_add_distrib,show 3*δ = δ+δ+δ by ring]
  refine add_le_add (add_le_add (hm _ (fun t => (t.1,t.2.1)) ?_)
    (hm _ (fun t => (t.1,t.2.2)) ?_)) (hm _ (fun t => (t.2.1,t.2.2)) ?_)
  all_goals
    rintro ⟨i,j,l⟩ hx ⟨i',j',l'⟩ hy e
    have h₁ := level_eq hx
    have h₂ := level_eq hy
    simp only [Prod.mk.injEq] at e ⊢
    dsimp at h₁ h₂
    omega

include hC hbox htwo in
private theorem slice_count {δ : ℝ} {M : ℕ} (hm : Small M δ) (N : ℕ) :
    ((slice A M N).card : ℝ) ≤ C*(2:ℝ)^N*(3*δ) := by
  unfold slice
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (level_weight hm N) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  rw [← level_eq ht]
  exact pointwise hC hbox htwo M t.1 t.2.1 t.2.2 (mem_filter.mp ht).2.2

private theorem slice_cover (A : ℕ → ℕ → ℕ → Finset ℕ) (X M : ℕ) :
    anisoTail A X M ⊆ (range (Nat.log 2 X + 1)).biUnion (slice A M) := by
  intro k hk
  obtain ⟨_,i,j,l,hN,hM,hk⟩ := mem_anisoTail.mp hk
  refine mem_biUnion.mpr ⟨2*i+j+l,mem_range.mpr (by omega),
    mem_biUnion.mpr ⟨(i,j,l),mem_filter.mpr ⟨?_,rfl,hM⟩,hk⟩⟩
  simp only [mem_product, mem_range]
  omega

private theorem volume_sum (X : ℕ) (hX : 1 ≤ X) :
    (∑ N ∈ range (Nat.log 2 X + 1), (2:ℝ)^N) ≤ 2*X := by
  have h : (2:ℝ)^(Nat.log 2 X) ≤ X := by exact_mod_cast Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
  rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1),pow_succ]
  norm_num
  linarith

include hC in
/-- The cutoff works for every family with the same box constant C. -/
theorem aniso_sum_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ (A : ℕ → ℕ → ℕ → Finset ℕ),
      (∀ i j l : ℕ, ((A i j l).card : ℝ) ≤
        C*(2:ℝ)^(2*i+j+l)/(1+((min i (max j l):ℕ):ℝ))^(201/100:ℝ)) →
      (∀ i j l : ℕ, i ≤ min j l → ((A i j l).card : ℝ) ≤
        C*(2:ℝ)^(2*i+j+l)/((1+(i:ℝ))^(201/100-63/50:ℝ)*(1+((min j l:ℕ):ℝ))^(63/50:ℝ))) →
      ∀ X : ℕ, 1 ≤ X → ((anisoTail A X M).card : ℝ) ≤ ε*X := by
  let δ := ε/(6*(C+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hle : 6*C*δ ≤ ε := by
    have he : 6*(C+1)*δ = ε := by unfold δ; field_simp
    linarith
  filter_upwards [small_tail δ hd] with M hm
  intro A h₁ h₂ X hX
  calc
    _ ≤ ∑ N ∈ range (Nat.log 2 X + 1), ((slice A M N).card : ℝ) := by
      exact_mod_cast (card_le_card (slice_cover A X M)).trans card_biUnion_le
    _ ≤ ∑ N ∈ range (Nat.log 2 X + 1), C*(2:ℝ)^N*(3*δ) :=
      sum_le_sum (fun N _ => slice_count hC h₁ h₂ hm N)
    _ ≤ C*(2*X)*(3*δ) := by
      rw [← sum_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (volume_sum X hX) hC)
        (by positivity)
    _ = 6*C*δ*X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hle (by positivity)

include hC hbox htwo in
/-- Uniform negligible tail outside the bounded-pair and comparable cases. -/
theorem aniso_sum (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ X : ℕ, 1 ≤ X → ((anisoTail A X M).card : ℝ) ≤ ε*X := by
  obtain ⟨M,hM⟩ := (aniso_sum_uniform hC ε hε).exists
  exact ⟨M,hM A hbox htwo⟩

end MooreDensity.DetBox
end
