module

public import WindowDensity
public import DichotomyDensity
public import ArtinProduct
public import Nonembedding

/-!
# Upper densities for fixed and large jumps below the affine-plane maximum
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open SharpMoore.General Finset Filter Asymptotics
open scoped Classical Topology

def primeRatio (P : ℕ → Prop) (X : ℕ) : ℝ :=
  ((X.primesLE.filter P).card:ℝ)/X.primeCounting

theorem primeRatio_lower (P : ℕ → Prop) :
    IsBoundedUnder (· ≥ ·) atTop (primeRatio P) :=
  ⟨0,eventually_map.mpr (Eventually.of_forall fun _ => by unfold primeRatio; positivity)⟩

theorem primeRatio_upper (P : ℕ → Prop) :
    IsBoundedUnder (· ≤ ·) atTop (primeRatio P) := by
  refine ⟨1,eventually_map.mpr (Eventually.of_forall fun X => ?_)⟩
  apply div_le_one_of_le₀ _ (by positivity)
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact Nat.cast_le.mpr (card_filter_le _ _)

theorem transfer_upper {P Q : ℕ → Prop}
    (h : ∀ q, q.Prime → Restricted (q+1) → (q%4=1 → Exact (q+1)) → P q → Q q) :
    limsup (primeRatio P) atTop ≤ limsup (primeRatio Q) atTop := by
  have hπ : (fun X : ℕ => (X:ℝ)/Real.log X) ~[atTop] (fun X : ℕ => (X.primeCounting:ℝ)) := by
    simpa only [Function.comp_def,Nat.floor_natCast] using
      Nat.isEquivalent_primeCounting.symm.comp_tendsto tendsto_natCast_atTop_atTop
  have hs := (((all_prime_little odd_restriction even_restriction).add exceptional_count).trans_isEquivalent hπ
    ).tendsto_div_nhds_zero
  apply (limsup_le_iff (primeRatio_lower P).isCoboundedUnder_le (primeRatio_upper P)).mpr
  intro y hy
  obtain ⟨z,hz,hzy⟩ := exists_between hy
  have he := (limsup_le_iff (primeRatio_lower Q).isCoboundedUnder_le
    (primeRatio_upper Q)).mp le_rfl z hz
  filter_upwards [he, hs.eventually (gt_mem_nhds (sub_pos.mpr hzy))] with X hX hX'
  have hi : X.primesLE.filter P ⊆ X.primesLE.filter Q ∪
      (allPrimeExceptions Restricted X ∪ primeExceptions Exact X) := by
    intro q hq
    obtain ⟨hm,hp⟩ := mem_filter.mp hq
    obtain ⟨hu,hpr⟩ := Nat.mem_primesLE.mp hm
    by_cases hh : Restricted (q+1)
    · by_cases he : q%4=1 → Exact (q+1)
      · exact mem_union_left _ (mem_filter.mpr ⟨hm,h q hpr hh he hp⟩)
      · push Not at he
        exact mem_union_right _ (mem_union_right _ (mem_primeExceptions.mpr
          ⟨hpr.pos,hu,hpr,he⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_allPrimeExceptions.mpr ⟨hu,hpr,hh⟩))
  calc
    _ ≤ primeRatio Q X + (((allPrimeExceptions Restricted X).card:ℝ) +
        ((primeExceptions Exact X).card:ℝ))/X.primeCounting := by
      unfold primeRatio
      rw [← add_div, ← Nat.cast_add, ← Nat.cast_add]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr ((card_le_card hi).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left (card_union_le _ _) _)))) (by positivity)
    _ < z+(y-z) := add_lt_add hX hX'
    _ = y := by ring

/-- A nontop maximum whose class-size excess over k(k−1) exceeds the cutoff square. -/
def LargeJump (Y q : ℕ) : Prop :=
  ∃ n : ℕ, IsGreatest (sortedOrders (q+1) (Real.sqrt (q+1:ℕ))) n ∧
    n ≠ 2*(q+1)^2 ∧ 2*((q+1)*q+Y^2) < n

theorem jump_tail (Y : ℕ) (hY : 1 ≤ Y) :
    limsup (primeRatio (LargeJump Y)) atTop ≤
      limsup (fun X : ℕ => ((squareTail X Y).card:ℝ)/X.primeCounting) atTop := by
  apply transfer_upper (Q:=fun q => ∃ d : ℕ, Y < d ∧ d^2 ∣ q+1)
  rintro q _ h _ ⟨n,hn,ht,hl⟩
  rcases h.shape hn with he|he|⟨a,_,_,_,⟨r,hr⟩,hd,he⟩
  · exact False.elim (ht he)
  · rw [he,planeSize,Nat.add_sub_cancel] at hl
    have := Nat.one_le_pow 2 Y hY
    omega
  · rw [he,Nat.add_sub_cancel] at hl
    rw [← sq] at hr
    refine ⟨r,?_,hr ▸ hd⟩
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega

end
end MooreDensity

