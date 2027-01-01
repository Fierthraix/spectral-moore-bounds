module

public import UniversalTail
public import WideFinal
public import ExcessTail

/-!
# Classification of maxima at the square-root cutoff

Applying the weighted box estimate. Outside a set of
density zero, every maximum above 2k(k−1) is a plane order, a square
excess in residues 0 and 1, or a Pythagorean excess in residue 3.
-/

@[expose] public section
namespace MooreDensity.DetBox.Wide

open SharpMoore SharpMoore.General MooreGeometry Finset Filter
open scoped Classical Topology

def Whole (k : ℕ) : Prop :=
  ∃ n : ℕ, IsGreatest (sortedOrders k (Real.sqrt k)) n ∧
    ((n = 2*k^2 ∧ (k%4=0 ∨ k%4=3) ∧ AffineBlocks k) ∨
      n ≤ 2*k*(k-1) ∨
      ∃ a : ℕ, 1 ≤ a ∧ a < k-1 ∧ n = 2*(k*(k-1)+a) ∧
        (((k%4=0 ∨ k%4=1) ∧ Odd a ∧ IsSquare a ∧ a ∣ k*(k-1)) ∨
         (k%4=3 ∧ Pythagorean k a)))

private theorem even_forbidden : DensityZero fun k => 17 ≤ k ∧ ∃ a : ℕ,
    1 ≤ a ∧ a < k-1 ∧ IsGreatest (sortedOrders k (Real.sqrt k)) (2*(k*(k-1)+a)) ∧
    Even a := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds wide_even_sparse
    (fun _ => by positivity) ?_
  intro X
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro k hk
  obtain ⟨hi,hk,a,ha,ha',hm,he⟩ := mem_natSelected.mp hk
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,(mem_Icc.mp hi).2⟩,a,ha,ha',hm,.inl he⟩

theorem whole_classes : DensityZero fun k => 17 ≤ k ∧ ¬Whole k := by
  apply (((all_atypical small_tail).or typical_top).or even_forbidden).mono
  rintro k ⟨hk,h⟩
  by_contra hn
  obtain ⟨n,hm⟩ := sorted_maximum hk
  apply h
  refine ⟨n,hm,?_⟩
  by_cases ht : n=2*k^2
  · subst n
    have hp : ¬(k%4=1 ∨ k%4=2) := fun ho => hn (.inl (.inr ⟨ho,hk,hm⟩))
    exact .inl ⟨rfl,by omega,(sorted_top hk).mp hm⟩
  right
  rcases le_or_gt n (2*k*(k-1)) with hl|hl
  · exact .inl hl
  rw [mul_assoc] at hl
  have hg := hm.1
  rw [sorted_eq (by omega)] at hg
  obtain ⟨V,hV,G,hG,hc,hr,hs,hcard⟩ := hg
  have := hc.nonempty
  obtain ⟨a,ha,ha',hd,hc',_⟩ := near_tests G (by omega) (.inr hk) hr hs (by omega)
  have he : k*(k-1)+k=k^2 := by rw [← mul_add_one,Nat.sub_add_cancel (by omega),sq]
  have hu : a < k-1 := by
    by_contra! _
    have hn' : n=2*(k^2-1) := by omega
    exact sorted_never hk (hn' ▸ hm)
  have horder : n = 2*(k*(k-1)+a) := by omega
  have hm' : IsGreatest (sortedOrders k (Real.sqrt k)) (2*(k*(k-1)+a)) := horder ▸ hm
  have ho : Odd a := Nat.not_even_iff_odd.mp fun hev => hn (.inr ⟨hk,a,ha,hu,hm',hev⟩)
  have hp : (IsSquare a ∧ (k%4=0 ∨ k%4=1)) ∨ (k%4=3 ∧ Pythagorean k a) := by
    by_contra hb
    exact hn (.inl (.inl ⟨hk,a,ha,hu,hm',hb⟩))
  exact .inr ⟨a,ha,hu,horder,hp.imp_left (fun hq => ⟨hq.2,ho,hq.1,hd⟩)⟩

/-- The upper bound holds for every order in the sorted model. -/
theorem whole_two : DensityZero fun k => 17 ≤ k ∧ k%4=2 ∧
    ¬(∀ n ∈ sortedOrders k (Real.sqrt k), n ≤ 2*k*(k-1)) := by
  apply whole_classes.mono
  rintro k ⟨hk,hr,hn⟩
  refine ⟨hk,?_⟩
  rintro ⟨n,hm,h⟩
  apply hn
  intro m hmem
  have hm' : m ≤ n := hm.2 hmem
  rcases h with ⟨_,h₁,_⟩|h₁|⟨a,_,_,_,⟨h₁,_⟩|⟨h₁,_⟩⟩ <;> omega

/-- An arbitrary growing allowance bounds the absolute excess of the
maximum in residues 0 and 1, except when the maximum is the plane order. -/
theorem whole_zero_one {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) :
    DensityZero fun k => 17 ≤ k ∧ (k%4=0 ∨ k%4=1) ∧
      ∃ n, IsGreatest (sortedOrders k (Real.sqrt k)) n ∧
        n ≠ 2*k^2 ∧ 2*k*(k-1) + H k < n := by
  have hh : Tendsto (fun k => H k / 2) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [hH.eventually (eventually_ge_atTop (2*n))] with k hk
    omega
  apply (whole_classes.or (square_excess_zero hh)).mono
  rintro k ⟨hk,hr,n,hm,ht,hl⟩
  by_cases hw : Whole k
  · obtain ⟨m,hm',he⟩ := hw
    rw [← hm.unique hm'] at he
    rcases he with ⟨he,_⟩|he|⟨a,_,_,hn,⟨_,_,hs,hd⟩|⟨ho,_⟩⟩
    · exact (ht he).elim
    · omega
    · rw [mul_assoc 2 k] at hl
      exact .inr ⟨hk,a,by omega,hs,hd⟩
    · omega
  · exact .inl ⟨hk,hw⟩

/-- For residue 1 and for residue 0 without an affine plane, the bound
applies simultaneously to all feasible orders. -/
theorem whole_zero_one_orders {H : ℕ → ℕ} (hH : Tendsto H atTop atTop) :
    DensityZero fun k => 17 ≤ k ∧ (k%4=1 ∨ (k%4=0 ∧ ¬AffineBlocks k)) ∧
      ¬(∀ n ∈ sortedOrders k (Real.sqrt k), n ≤ 2*k*(k-1) + H k) := by
  apply ((whole_zero_one hH).or typical_top).mono
  rintro k ⟨hk,hr,h⟩
  obtain ⟨n,hm⟩ := sorted_maximum hk
  by_cases hn : n=2*k^2
  · subst n
    rcases hr with hr|⟨_,ha⟩
    · exact .inr ⟨.inl hr,hk,hm⟩
    · exact (ha ((sorted_top hk).mp hm)).elim
  refine .inl ⟨hk,by omega,n,hm,hn,?_⟩
  exact lt_of_not_ge fun hh => h fun _ hmem => (hm.2 hmem).trans hh

/-- Real allowances may be negative initially. No monotonicity is required. -/
theorem whole_zero_one_real {H : ℕ → ℝ} (hH : Tendsto H atTop atTop) :
    DensityZero fun k => 17 ≤ k ∧ (k%4=0 ∨ k%4=1) ∧
      ∃ n, IsGreatest (sortedOrders k (Real.sqrt k)) n ∧
        n ≠ 2*k^2 ∧ (↑(2*k*(k-1)) : ℝ) + H k < n := by
  have hh : Tendsto (fun k => ⌊H k⌋₊) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [hH.eventually (eventually_ge_atTop (n:ℝ))] with k hk
    exact Nat.le_floor hk
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hH.eventually (eventually_ge_atTop 0))
  have hf : DensityZero fun k => k < N := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x:=(N:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      (fun _ => by positivity) ?_
    intro X
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    exact (card_le_card (t := range N)
      (fun _ hk => mem_range.mpr (mem_natSelected.mp hk).2)).trans (card_range N).le
  apply ((whole_zero_one hh).or hf).mono
  rintro k ⟨hk,hr,n,hm,ht,hl⟩
  rcases lt_or_ge k N with he|he
  · exact .inr he
  refine .inl ⟨hk,hr,n,hm,ht,?_⟩
  have aux := lt_of_le_of_lt (add_le_add_right (Nat.floor_le (hN k he))
    (↑(2*k*(k-1)) : ℝ)) hl
  exact_mod_cast aux

end MooreDensity.DetBox.Wide
