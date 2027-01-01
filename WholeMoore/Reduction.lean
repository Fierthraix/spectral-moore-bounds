module

public import Truncation

/-!
# A reduction to fixed odd square class sizes
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open SharpMoore.General MooreGeometry Filter Finset
open scoped Classical Topology

theorem Restricted.false_dichotomy {q : ℕ} (h : Restricted (q+1))
    (hn : ¬Dichotomy (q+1)) :
    ∃ a : ℕ, Odd a ∧ IsSquare a ∧ classJump a q := by
  have hne : ¬ Exact (q+1) := fun he => hn he.dichotomy
  have hnp : ¬ AffineBlocks (q+1) := by
    intro hp
    exact hn ⟨h.1,⟨Exact.no_plane,fun he => False.elim (he hp)⟩,
      sorted_top h.1, fun _ => h.below⟩
  obtain ⟨n,hm⟩ := h.maximum
  rcases h.shape hm with rfl|rfl|⟨a,ha,hq,ho,hs,_,he⟩
  · exact False.elim (hnp ((sorted_top h.1).mp hm))
  · apply False.elim
    apply hne
    refine ⟨h.1,fun b hl hu => ?_⟩
    rcases hu.eq_or_lt with rfl|hlt
    · exact hm
    · exact h.below hl hlt
  · rw [Nat.add_sub_cancel] at hq he
    exact ⟨a,ho,hs,ha,hq,he ▸ hm⟩

theorem classJump.excludes {q a : ℕ} (h : classJump a q) : ¬ Dichotomy (q+1) := by
  rintro ⟨_,he,hp,_⟩
  obtain ⟨ha,hq,hm⟩ := h
  by_cases hf : AffineBlocks (q+1)
  · have := hm.unique (hp.mpr hf)
    rw [sq] at this
    nlinarith
  · have hh := (he.mpr hf).2 (Real.sqrt (q+1:ℕ)) (Real.sqrt_le_sqrt (by linarith)) le_rfl
    have := hm.unique hh
    rw [Nat.add_sub_cancel] at this
    omega

theorem fixed_reduction :
    negligible (fun q => ¬Dichotomy (q+1)) ↔
      ∀ a : ℕ, 1 < a → Odd a → IsSquare a → negligible (classJump a) := by
  constructor
  · exact fun h a _ _ _ => h.mono fun _ hj => hj.excludes
  · intro h
    let S (Y : ℕ) := (Ioc 1 (Y^2)).filter (fun a => Odd a ∧ IsSquare a)
    apply negligible_of_truncations (fun Y q => ∃ a ∈ S Y, classJump a q)
    · intro Y
      apply negligible.finite
      intro a ha
      obtain ⟨hm,ho,hs⟩ := mem_filter.mp ha
      exact h a (mem_Ioc.mp hm).1 ho hs
    · intro Y q hp hr he hn
      obtain ⟨a,ho,hs,hj⟩ := hr.false_dichotomy hn
      by_cases hy : a ≤ Y^2
      · exact Or.inl ⟨a,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hj.1,hy⟩,ho,hs⟩,hj⟩
      · obtain ⟨_,_,hd⟩ := classJump_forces hp hr he hj
        obtain ⟨r,heq⟩ := hs
        rw [← sq] at heq
        have hz : a ∣ q+1 := dvd_trans (dvd_mul_left _ 4) hd
        exact Or.inr ⟨r,lt_of_not_ge fun hl => hy (heq ▸ Nat.pow_le_pow_left hl 2),heq ▸ hz⟩

end
end MooreDensity

