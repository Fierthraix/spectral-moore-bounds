module

public import EucStep

/-!
# Early termination for a large Euclidean quotient
-/

@[expose] public section
namespace MooreDensity.DetBox.Euclid
noncomputable section


open Finset
open scoped Classical

def SparseAt (m : ℕ) (δ : ℝ) : Prop :=
  ∀ (l : Path) (f : Bool) (U V W : ℕ) (e n : ℤ),
    (e=1 ∨ e= -1) → (n=1 ∨ n= -1) → 2^m ≤ U → 2^m ≤ V → 2^m ≤ W →
    ((points l f m U V W e n).card:ℝ) ≤ (U:ℝ)*V*W*δ

theorem exit_large {m Y J M : ℕ} {δ : ℝ} (hd : SparseAt m δ)
    (hδ : 0 ≤ δ) (hy : 1 ≤ Y) (hj : 1 ≤ J) (hM : (2^m)^2 ≤ M) (hMJ : 2^m*J ≤ M)
    (l : Path) (f : Bool) {e n : ℤ}
    (he : e=1 ∨ e= -1) (hn : n=1 ∨ n= -1)
    (S : Finset ℕ) (h : ∀ k ∈ S, ∃ r s a b, Entry Y l f e n k r s a b ∧
      a ≤ M ∧ 2^m ≤ a/r ∧ M/(2^m*J) < r) :
    (S.card:ℝ) ≤ 4*Y*J*δ*(M:ℝ)^2/2^m := by
  let L : ℕ := 2^m
  let U := M/L
  have hl : 0<L := by unfold L; positivity
  have hu : L ≤ U := (Nat.le_div_iff_mul_le hl).mpr (by rw [← sq]; exact hM)
  have h₁ : L ≤ 2*U := by omega
  have h₂ : L ≤ Y*(2*U) := h₁.trans (Nat.le_mul_of_pos_left _ hy)
  have h₃ : L ≤ L*J := Nat.le_mul_of_pos_right _ hj
  let P := points l f m (2*U) (Y*(2*U)) (L*J) e n
  have hi : S ⊆ P.image (read l f) := by
    intro k hk
    obtain ⟨r,s,a,b,H,ha,hq,hr⟩ := h k hk
    have hr' : r ≤ U := (Nat.le_div_iff_mul_le hl).mpr (by
      rw [mul_comm]; exact ((Nat.le_div_iff_mul_le H.pos).mp hq).trans ha)
    have hs' : s < Y*(2*U) :=
      H.s₂.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) hy)
    have hr₀ := H.pos
    have ht : a/r < L*J := (Nat.div_lt_iff_lt_mul hr₀).mpr
      (ha.trans_lt (by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul (by positivity : 0<L*J)).mp hr))
    have hq' : 1 ≤ M/(L*J) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [one_mul]; exact hMJ)
    have hbig : 1 < r := hq'.trans_lt hr
    have h₀ := H.ord
    have h₁' := H.s₁.resolve_left hbig.ne'
    have h₂' := H.b₁.resolve_left (hbig.trans_le h₀).ne'
    have heq := H.det
    have hw := H.obs
    cases f <;> simp only [Bool.false_eq_true,↓reduceIte] at heq hw
    · exact records l false m _ _ _ hw hr₀ (by omega) (by omega) (by omega) heq
        (show r<2*U by omega) hs' ht
    · exact records l true m _ _ _ hw (by omega) (by omega) hr₀ (by omega) heq
        (show r<2*U by omega) hs' ht
  apply le_trans (Nat.cast_le.mpr ((card_le_card hi).trans card_image_le))
  apply le_trans (hd l f _ _ _ _ _ he hn h₁ h₂ h₃)
  have hmul : (U:ℝ)*L ≤ M := by exact_mod_cast Nat.div_mul_le_self M L
  rw [show (2:ℝ)^m=(L:ℝ) by simp [L],le_div_iff₀ (by positivity)]
  push_cast
  calc
    _ = 4*Y*J*δ*((U:ℝ)*L)^2 := by unfold L; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmul _) (by positivity)

end
end MooreDensity.DetBox.Euclid

