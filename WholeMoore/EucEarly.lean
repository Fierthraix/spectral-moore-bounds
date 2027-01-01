module

public import EucExit
public import EucCrude

/-!
# Uniform control of the terminating branch
-/

@[expose] public section
namespace MooreDensity.DetBox.Euclid
noncomputable section


open Finset
open scoped Classical

def Early (Y : ℕ) (ε : ℝ) (L R : ℕ) : Prop :=
  ∀ (M : ℕ), R ≤ M → ∀ (l : Path) (f : Bool) (e n : ℤ),
    (e=1 ∨ e= -1) → (n=1 ∨ n= -1) →
    ∀ S : Finset ℕ, (∀ k ∈ S, ∃ r s a b, Entry Y l f e n k r s a b ∧
      a ≤ M ∧ (r=1 ∨ L ≤ a/r)) → (S.card:ℝ) ≤ ε*(M:ℝ)^2/(2*L)

theorem early (Y : ℕ) (hy : 1 ≤ Y) (ε : ℝ) (hε : 0 < ε) :
    ∃ L R : ℕ, 2 ≤ L ∧ Early Y ε L R := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (4*((Y:ℝ)+1)/ε)
  have hj' : 0 < (J:ℝ) := lt_trans (by positivity) hJ
  have hj : 0 < J := by exact_mod_cast hj'
  let δ := ε/(16*Y*J)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨m,hm,hd⟩ := sparse_points hδ
  let L : ℕ := 2^m
  have hl : 2 ≤ L := by unfold L; simpa using Nat.pow_le_pow_right (by decide : 0<2) hm
  refine ⟨L,max (L^2) (L*J),hl,?_⟩
  intro M hM l f e n he hn S h
  let B := S.filter fun k => ∃ r s a b, Entry Y l f e n k r s a b ∧ r ≤ M/(L*J) ∧ a ≤ M
  have hs : B.card ≤ M/(L*J)*M*(Y+1) := entry_crude Y _ _ l f e n _ fun _ hk =>
    (mem_filter.mp hk).2
  have hL : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hsmall : (B.card:ℝ) ≤ ε*M^2/(4*L) := by
    apply le_trans (Nat.cast_le.mpr hs)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    have hq : ((M/(L*J):ℕ):ℝ) ≤ (M:ℝ)/(L*J) := by
      rw [← Nat.cast_mul]; exact Nat.cast_div_le
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq
      (by positivity)) (by positivity))
    have h₀ := (div_lt_iff₀ hε).mp hJ
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h₀.le (sq_nonneg (M:ℝ))]
  have hlarge : ((S \ B).card:ℝ) ≤ ε*M^2/(4*L) := by
    apply le_trans (exit_large (m:=m) (J:=J) (M:=M) hd hδ.le hy hj
      (le_trans (le_max_left _ _) hM) (le_trans (le_max_right _ _) hM) l f he hn _ ?_)
    · rw [show (2:ℝ)^m=(L:ℝ) by simp [L]]
      unfold δ
      exact le_of_eq (by field_simp; ring)
    intro k hk
    obtain ⟨hk,hk'⟩ := mem_sdiff.mp hk
    obtain ⟨r,s,a,b,H,ha,hq⟩ := h k hk
    have hr : M/(L*J) < r := lt_of_not_ge fun hh =>
      hk' (mem_filter.mpr ⟨hk,r,s,a,b,H,hh,ha⟩)
    refine ⟨r,s,a,b,H,ha,?_,hr⟩
    rcases hq with rfl|h'
    · have : 1 ≤ M/(L*J) :=
        (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [one_mul]; exact (le_max_right _ _).trans hM)
      omega
    · exact h'
  have hcard := card_sdiff_add_card_eq_card (show B ⊆ S from filter_subset _ _)
  have hc : ((S \ B).card:ℝ)+B.card=S.card := by exact_mod_cast hcard
  rw [← hc]
  apply (add_le_add hlarge hsmall).trans
  exact le_of_eq (by ring)

end
end MooreDensity.DetBox.Euclid

