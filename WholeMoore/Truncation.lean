module

public import JumpBounds

/-!
# Passing from bounded square parameters to all parameters
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open Finset Filter
open scoped Classical Topology

def negligible (P : ℕ → Prop) : Prop := Tendsto (primeRatio P) atTop (𝓝 0)

theorem negligible.mono {P Q : ℕ → Prop} (h : negligible Q)
    (hi : ∀ q, P q → Q q) : negligible P := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · intro X
    unfold primeRatio
    positivity
  · intro X
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro q hq
    obtain ⟨hx,hp⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hx,hi q hp⟩

theorem primeRatio_or (P Q : ℕ → Prop) (X : ℕ) :
    primeRatio (fun q => P q ∨ Q q) X ≤ primeRatio P X + primeRatio Q X := by
  unfold primeRatio
  rw [← add_div,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro q h
  simp only [mem_filter,mem_union] at h ⊢
  tauto

theorem negligible.union {P Q : ℕ → Prop} (h : negligible P) (h' : negligible Q) :
    negligible (fun q => P q ∨ Q q) := by
  unfold negligible at *
  have ht := h.add h'
  rw [add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht _ (primeRatio_or P Q)
  intro X
  unfold primeRatio
  positivity

theorem negligible.finite {P : ℕ → ℕ → Prop} (S : Finset ℕ)
    (h : ∀ d ∈ S, negligible (P d)) : negligible (fun q => ∃ d ∈ S, P d q) := by
  induction S using Finset.induction with
  | empty =>
    have he : primeRatio (fun q => ∃ d ∈ (∅ : Finset ℕ), P d q) = fun _ => 0 := by
      funext; simp [primeRatio]
    unfold negligible
    rw [he]
    exact tendsto_const_nhds
  | @insert d S _ ih =>
    have h₁ := h d (mem_insert_self _ _)
    have h₂ := ih fun a ha => h a (mem_insert_of_mem ha)
    apply (h₁.union h₂).mono
    intro q hq
    simpa only [exists_mem_insert] using hq

theorem negligible_of_upper {P : ℕ → Prop} (hu : limsup (primeRatio P) atTop ≤ 0) :
    negligible P := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall (fun _ => ha.trans_le (by unfold primeRatio; positivity)),?_⟩
  intro b hb
  exact (limsup_le_iff (primeRatio_lower _).isCoboundedUnder_le (primeRatio_upper _)).mp hu b hb

/-- To prove sparsity for an event covered by square divisors, it is enough
to prove it after each fixed truncation. -/
theorem negligible_of_truncations {P : ℕ → Prop} (B : ℕ → ℕ → Prop)
    (hb : ∀ Y, negligible (B Y))
    (hc : ∀ Y q, q.Prime → Restricted (q+1) → (q%4=1 → Exact (q+1)) → P q →
      B Y q ∨ ∃ d : ℕ, Y < d ∧ d^2 ∣ q+1) :
    negligible P := by
  apply negligible_of_upper
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  obtain ⟨Y,hY⟩ := exists_nat_gt (8/ε)
  have hδ : 4/((Y:ℝ)+1) < ε/2 := by
    have hh := (div_lt_iff₀ hε).mp hY
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith
  let T (q : ℕ) := ∃ d : ℕ, Y < d ∧ d^2 ∣ q+1
  have ht : limsup (primeRatio T) atTop ≤ 4/((Y:ℝ)+1) := sharp_tail Y
  refine (transfer_upper (Q:=fun q => B Y q ∨ T q) (hc Y)).trans ?_
  apply limsup_le_of_le (primeRatio_lower _).isCoboundedUnder_le
  have ht' := (limsup_le_iff (primeRatio_lower T).isCoboundedUnder_le
    (primeRatio_upper T)).mp ht _ hδ
  have hb' : Tendsto (primeRatio (B Y)) atTop (𝓝 0) := hb Y
  filter_upwards [ht',hb'.eventually (gt_mem_nhds (half_pos hε))] with X hX hB
  apply (primeRatio_or (B Y) T X).trans
  exact (add_le_add hB.le hX.le).trans_eq (add_halves ε)

end
end MooreDensity

