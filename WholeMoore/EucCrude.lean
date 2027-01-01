module

public import EucStep
public import EucTrivial

/-!
# Counting initial and terminal Euclidean boxes

Both orientations give the same product bound. At a node with
coefficient c each first coordinate is at most N/c, and the resulting
square box costs at most twice the node potential times N².
-/

@[expose] public section
namespace MooreDensity.DetBox.Euclid

theorem entry_crude (Y A B : ℕ) (l : Path) (f : Bool) (e n : ℤ) (S : Finset ℕ)
    (h : ∀ k ∈ S, ∃ r s a b, Entry Y l f e n k r s a b ∧ r ≤ A ∧ a ≤ B) :
    S.card ≤ A*B*(Y+1) := by
  cases f
  · apply crude l e n A B Y
    intro k hk
    obtain ⟨r,s,a,b,H,hr,ha⟩ := h k hk
    exact ⟨r,s,a,b,H.pos,H.pos.trans_le H.ord,hr,ha,H.s₂,H.det,H.obs⟩
  · rw [mul_comm A B]
    apply crude l e n B A Y
    intro k hk
    obtain ⟨r,s,a,b,H,hr,ha⟩ := h k hk
    exact ⟨a,b,r,s,H.pos.trans_le H.ord,H.pos,ha,hr,H.b₂,H.det,H.obs⟩

theorem entry_bound (Y c N d : ℕ) (l : Path) (f : Bool) (e n : ℤ)
    (S : Finset ℕ) (hc : 1 ≤ c) (hd : d ≤ c)
    (h : ∀ k ∈ S, ∃ r s a b, Entry Y l f e n k r s a b ∧ c*a ≤ N) :
    (S.card : ℝ) ≤ 2*((Y:ℝ)+1)*N^2*potential c d := by
  have hcr : S.card ≤ (N/c)*(N/c)*(Y+1) := by
    apply entry_crude Y (N/c) (N/c) l f e n
    intro k hk
    obtain ⟨r,s,a,b,H,ha⟩ := h k hk
    have ha' : a ≤ N/c := (Nat.le_div_iff_mul_le hc).mpr (by rwa [mul_comm])
    exact ⟨r,s,a,b,H,H.ord.trans ha',ha'⟩
  let z : ℝ := ↑(N/c:ℕ)
  have hz : 0 ≤ z := Nat.cast_nonneg _
  have hcp : 0 < (c:ℝ) := by exact_mod_cast hc
  have hdc : (d:ℝ) ≤ c := by exact_mod_cast hd
  have hcz : (c:ℝ)*z ≤ N := by unfold z; exact_mod_cast Nat.mul_div_le N c
  have hs : z^2 ≤ 2*(N:ℝ)^2*potential c d := by
    unfold potential
    rw [← mul_div_assoc,mul_one]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ z^2*((c:ℝ)*(c+c)) := by gcongr
      _ = 2*((c:ℝ)*z)^2 := by ring
      _ ≤ _ := by gcongr
  calc
    _ ≤ z^2*((Y:ℝ)+1) := by unfold z; rw [sq]; exact_mod_cast hcr
    _ ≤ 2*(N:ℝ)^2*potential c d*((Y:ℝ)+1) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

end MooreDensity.DetBox.Euclid

