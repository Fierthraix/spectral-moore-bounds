module

public import WideResidual
public import FixedXY
public import FixedDensity
public import EucBalance
public import WideEven
public import TypicalDensity

/-!
# Reduction of the density-one classification to the large-box estimate

For a large class the earlier linear-scale result applies. Otherwise
the determinant grid has y ≤ u. The two orientations then reduce to
their large-index tails, the three bounded pairs and comparable rows.
The large-index estimate is the sole input left explicit here.
-/

@[expose] public section
namespace MooreDensity.DetBox.Wide

open SharpMoore.General Finset Filter
open scoped Topology Classical

private def universalBad (k : ℕ) : Prop :=
  17 ≤ k ∧ ∃ a : ℕ, 1 ≤ a ∧ a < k-1 ∧
    IsGreatest (sortedOrders k (Real.sqrt k)) (2*(k*(k-1)+a)) ∧
    ¬ ((IsSquare a ∧ (k%4=0 ∨ k%4=1)) ∨ (k%4=3 ∧ Pythagorean k a))

private def badXY (B k : ℕ) : Prop :=
  ∃ a b u y v x, Grid k a b u y v x ∧ x ≤ B ∧ y ≤ B ∧
    ¬(IsSquare a ∧ (k%4=0 ∨ k%4=1))

private theorem tail_mono {A : ℕ → ℕ → ℕ → Finset ℕ} {X M N : ℕ} (h : N ≤ M) :
    anisoTail A X M ⊆ anisoTail A X N := by
  intro k hk
  obtain ⟨hi,i,j,d,hl,hn,ha⟩ := mem_anisoTail.mp hk
  exact mem_anisoTail.mpr ⟨hi,i,j,d,hl,fun hh => hn (by omega),ha⟩

private theorem cover (C : ℝ) (M N X : ℕ) :
    natSelected universalBad X ⊆ natSelected (atypical 2) X ∪ wideEven X ∪ normalExceptions C X ∪
      anisoTail (degrees C false) X M ∪ anisoTail (degrees C true) X N ∪
      natSelected (badXY (residualBound (max M N))) X ∪ rest (residualBound (max M N)) X := by
  intro k hk
  obtain ⟨hi,hk,a,ha,ha',hm,hn⟩ := mem_natSelected.mp hk
  have hx := (mem_Icc.mp hi).2
  simp only [mem_union]
  by_cases h₂ : k ≤ 2*a
  · exact .inl (.inl (.inl (.inl (.inl (.inl
      (mem_natSelected.mpr ⟨hi,hk,a,ha,ha',h₂,hm,fun he => hn (.inr he)⟩))))))
  by_cases he : Even a ∨ Even (k*(k-1)/a+1)
  · exact .inl (.inl (.inl (.inl (.inl (.inr
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,hx⟩,a,ha,ha',hm,he⟩))))))
  by_cases ho : ordinary C k
  · have h₀ : Odd a ∧ Odd (k*(k-1)/a+1) := by
      rw [← Nat.not_even_iff_odd,← Nat.not_even_iff_odd,← not_or]
      exact he
    obtain ⟨hd,ht⟩ := wide_tests hk ha ha' hm
    obtain ⟨u,y,v,x,G⟩ := wide_grid ha ha' hd h₀.1 h₀.2 ht
    have hyu : y ≤ u := by
      apply Nat.le_of_mul_le_mul_left _ G.pos.2.2.2
      have hsub : k = x*u+a := by rw [G.degree,G.classSize,mul_add]
      rw [← G.classSize]
      omega
    rcases wide_residual G (max M N) hx hyu ho with hf|ht|⟨hx',hy'⟩|hr
    · exact .inl (.inl (.inl (.inr (tail_mono (le_max_left M N) hf))))
    · exact .inl (.inl (.inr (tail_mono (le_max_right M N) ht)))
    · exact .inl (.inr (mem_natSelected.mpr
        ⟨hi,a,_,u,y,v,x,G,hx',hy',fun z => hn (.inl z)⟩))
    · exact .inr (in_rest hi G (fun z => hn (.inr z)) hr)
  · left; left; left; left; right
    unfold ordinary at ho
    push Not at ho
    exact mem_normalExceptions.mpr ⟨mem_Icc.mpr ⟨by omega,hx⟩,ho⟩

private theorem merge_bound {S R : Finset ℕ} {a b : ℝ}
    (hs : (S.card:ℝ) ≤ a) (hr : (R.card:ℝ) ≤ b) :
    ((S ∪ R).card:ℝ) ≤ a+b := by
  apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
  rw [Nat.cast_add]
  exact add_le_add hs hr

theorem all_atypical
    (hsmall : ∀ (C : ℝ), 0 < C → ∀ (f : Bool) (ε : ℝ), 0 < ε →
      ∃ M : ℕ, ∀ X : ℕ, 1 ≤ X → ((anisoTail (degrees C f) X M).card:ℝ) ≤ ε*X) :
    DensityZero fun k => 17 ≤ k ∧ ∃ a : ℕ, 1 ≤ a ∧ a < k-1 ∧
      IsGreatest (sortedOrders k (Real.sqrt k)) (2*(k*(k-1)+a)) ∧
      ¬ ((IsSquare a ∧ (k%4=0 ∨ k%4=1)) ∨ (k%4=3 ∧ Pythagorean k a)) := by
  change DensityZero universalBad
  apply tendsto_order.mpr
  refine ⟨fun z hz => Eventually.of_forall fun X => lt_of_lt_of_le hz (by positivity),?_⟩
  intro z hz
  let ε := z/8
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨C,hC,hnorm⟩ := normal_order ε hε
  obtain ⟨M,hM⟩ := hsmall C hC false ε hε
  obtain ⟨N,hN⟩ := hsmall C hC true ε hε
  let B := residualBound (max M N)
  have ht : DensityZero (badXY B) := fixed_xy_zero B
  have hl := atypical_zero 2 (by decide)
  unfold DensityZero at ht hl
  filter_upwards [eventually_ge_atTop 1,hl.eventually_lt_const hε,
    wide_even_sparse.eventually_lt_const hε,ht.eventually_lt_const hε,
    (rest_sparse B (residualBound_pos _)).eventually_lt_const hε] with X hx h₁ h₂ h₃ h₄
  have hx' : 0 < (X:ℝ) := by positivity
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (cover C M N X))) hx'.le)
  rw [div_lt_iff₀ hx']
  apply lt_of_le_of_lt (merge_bound (merge_bound (merge_bound (merge_bound
    (merge_bound (merge_bound ((div_lt_iff₀ hx').mp h₁).le ((div_lt_iff₀ hx').mp h₂).le)
      (hnorm X hx)) (hM X hx)) (hN X hx)) ((div_lt_iff₀ hx').mp h₃).le)
        ((div_lt_iff₀ hx').mp h₄).le)
  unfold ε
  nlinarith

end MooreDensity.DetBox.Wide
