module

public import EucEarly

/-!
# Iterating the Euclidean contraction in every transformed box
-/

@[expose] public section
namespace MooreDensity.DetBox.Euclid
noncomputable section


open Finset
open scoped Classical

def Node (Y c d N : ℕ) (l : Path) (f : Bool) (e n : ℤ) (k : ℕ) : Prop :=
  ∃ r s a b, Entry Y l f e n k r s a b ∧ c*a+d*r ≤ N

theorem descends {Y c d N : ℕ} {l : Path} {f : Bool} {e n : ℤ} {k r s a b : ℕ}
    (h : Entry Y l f e n k r s a b) (hr : 2 ≤ r) (hc : c*a+d*r ≤ N) :
    Node Y (a/r*c+d) c N ((f,a/r)::l) (!f) e n k := by
  refine ⟨_,_,_,_,h.next hr,?_⟩
  convert hc using 1
  calc
    _ = c*(a%r+r*(a/r))+d*r := by ring
    _ = _ := by rw [Nat.mod_add_div]

theorem rec_bound {Y L R : ℕ} {ε : ℝ} (hε : 0 < ε) (hL : 2 ≤ L)
    (H : Early Y ε L R) {e n : ℤ} (he : e=1 ∨ e= -1) (hn : n=1 ∨ n= -1)
    (m N c d : ℕ) (l : Path) (f : Bool) (S : Finset ℕ)
    (hc : d ≤ c) (hd : 1 ≤ d) (hN : R*L^m*c ≤ N)
    (hs : ∀ k ∈ S, Node Y c d N l f e n k) :
    (S.card:ℝ) ≤ (ε+2*((Y:ℝ)+1)*(1-1/(L:ℝ))^m)*N^2*potential c d := by
  have hc' : 1 ≤ c := hd.trans hc
  induction m generalizing c d l f S with
  | zero =>
    apply le_trans (entry_bound Y c N d l f e n S hc' hc ?_)
    · rw [pow_zero,mul_one]
      have hpot : 0 ≤ potential c d := by unfold potential; positivity
      gcongr
      linarith
    intro k hk
    obtain ⟨r,s,a,b,h,h'⟩ := hs k hk
    exact ⟨r,s,a,b,h,by omega⟩
  | succ m ih =>
    let B := S.filter fun k => ∃ r s a b, Entry Y l f e n k r s a b ∧
      a ≤ N/c ∧ (r=1 ∨ L ≤ a/r)
    let A := fun t => S.filter (Node Y (t*c+d) c N ((f,t)::l) (!f) e n)
    have hi : S ⊆ B ∪ ((Ico 1 L).biUnion A) := by
      intro k hk
      obtain ⟨r,s,a,b,h,h'⟩ := hs k hk
      by_cases hb : r=1 ∨ L ≤ a/r
      · exact mem_union_left _ (mem_filter.mpr ⟨hk,r,s,a,b,h,
          (Nat.le_div_iff_mul_le hc').mpr (by rw [mul_comm]; omega),hb⟩)
      have hp := h.pos
      have ha : 1 ≤ a/r := (Nat.le_div_iff_mul_le hp).mpr (by simpa using h.ord)
      exact mem_union_right _ (mem_biUnion.mpr ⟨a/r,mem_Ico.mpr ⟨ha,by omega⟩,
        mem_filter.mpr ⟨hk,descends h (by omega) h'⟩⟩)
    have hr : R ≤ N/c := (Nat.le_div_iff_mul_le hc').mpr (le_trans
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))) hN)
    apply le_trans (Nat.cast_le.mpr ((card_le_card hi).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))))
    rw [Nat.cast_add,Nat.cast_sum]
    apply le_trans _ (potential_step c d L m N (2*((Y:ℝ)+1)) ε hc hd hL (by positivity) hε.le)
    apply add_le_add
    · apply le_trans (H (N/c) hr l f e n he hn B fun _ hk => (mem_filter.mp hk).2)
      have hdiv : ((N/c:ℕ):ℝ) ≤ (N:ℝ)/c := Nat.cast_div_le
      have hcp : 0 < (c:ℝ) := by positivity
      apply le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv 2) hε.le)
        (by positivity))
      exact le_of_eq (by ring)
    · apply sum_le_sum
      intro t ht
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp ht
      have htc : c ≤ t*c+d := le_trans (Nat.le_mul_of_pos_left c h₁) (Nat.le_add_right _ _)
      have h₃ : t*c+d ≤ L*c :=
        le_trans (Nat.add_le_add_left hc _) (by rw [← Nat.succ_mul]; gcongr; omega)
      have hn' : R*L^m*(t*c+d) ≤ N := by
        apply le_trans (Nat.mul_le_mul_left _ h₃)
        rw [pow_succ] at hN
        simpa only [mul_assoc] using hN
      exact ih _ _ _ _ _ htc hc' hn' (fun _ hk => (mem_filter.mp hk).2) (hc'.trans htc)

end
end MooreDensity.DetBox.Euclid

