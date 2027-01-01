module

public import ArtinDefs
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Artin product and an elementary strict lower bound

All primes through 27 are handled exactly. The larger primes are bounded
using a telescoping sum over all odd integers starting at 29.
-/

@[expose] public section
namespace MooreDensity
open Finset Filter
open scoped Topology
noncomputable section

private theorem artin_mem (p Y : ℕ) :
    p ∈ artinPrimes Y ↔ (p ≤ Y ∧ p.Prime) ∧ 2 < p := by
  rw [artinPrimes,mem_filter,Nat.mem_primesLE]

private theorem factor_pos (p : ℕ) (hp : 2 < p) :
    0 ≤ 1 - 1 / ((p:ℝ)*(p-1)) := by
  have hh : 2 < (p:ℝ) := by exact_mod_cast hp
  have h₁ : 0 < (p:ℝ) := by linarith
  have h₂ : 0 < (p:ℝ)-1 := by linarith
  field_simp
  nlinarith

private theorem partial_nonneg (Y : ℕ) : 0 ≤ artinPartial Y :=
  mul_nonneg (by norm_num) (prod_nonneg (fun p hp => factor_pos p ((artin_mem p Y).mp hp).2))

theorem artin_antitone : Antitone artinPartial := by
  intro X Y hXY
  have hs : artinPrimes X ⊆ artinPrimes Y := by
    intro p hp
    obtain ⟨⟨h,hp⟩,h'⟩ := (artin_mem _ _).mp hp
    exact (artin_mem _ _).mpr ⟨⟨h.trans hXY,hp⟩,h'⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
  apply prod_le_prod_of_subset_of_le_one₀ hs
  · exact fun p hp => factor_pos p ((artin_mem p Y).mp hp).2
  · intro p hp _
    have h : 2 < (p:ℝ) := by exact_mod_cast ((artin_mem _ _).mp hp).2
    have : 0 < (p:ℝ)-1 := by linarith
    exact sub_le_self _ (by positivity)

theorem artin_limit : Tendsto artinPartial atTop (𝓝 artin) :=
  tendsto_atTop_ciInf artin_antitone ⟨0,by rintro _ ⟨Y,rfl⟩; exact partial_nonneg Y⟩

private theorem artin_base : 37/100 < artinPartial 27 * (53/54) := by
  have he : artinPrimes 27 = ({3,5,7,11,13,17,19,23} : Finset ℕ) := by decide
  rw [artinPartial,he]
  norm_num [prod_insert]

private theorem partial_step (Y : ℕ) (hY : 27 ≤ Y) (ho : Odd Y) :
    artinPartial Y - artinPartial 27 / (((Y:ℝ)+2)*Y) ≤ artinPartial (Y+2) := by
  have hpos : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have h27 := partial_nonneg 27
  have hodd (p : ℕ) (hp : p ∈ artinPrimes (Y+2)) :
      p ∈ artinPrimes Y ∨ p = Y+2 := by
    obtain ⟨⟨hle,hpp⟩,hp2⟩ := (artin_mem _ _).mp hp
    have h₁ := Nat.odd_iff.mp ho
    have h₂ := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2.ne')
    rcases le_or_gt p Y with h|h
    · exact Or.inl ((artin_mem _ _).mpr ⟨⟨h,hpp⟩,hp2⟩)
    · right; omega
  have hs : artinPrimes Y ⊆ artinPrimes (Y+2) := by
    intro p hp
    obtain ⟨⟨hle,hpp⟩,hp2⟩ := (artin_mem _ _).mp hp
    exact (artin_mem _ _).mpr ⟨⟨by omega,hpp⟩,hp2⟩
  by_cases hp : Y+2 ∈ artinPrimes (Y+2)
  · have he : artinPrimes (Y+2) = insert (Y+2) (artinPrimes Y) := by
      ext p
      exact ⟨fun h => mem_insert.mpr (hodd p h).symm,
        fun h => (mem_insert.mp h).elim (fun e => e.symm ▸ hp) (fun h => hs h)⟩
    have hn : Y+2 ∉ artinPrimes Y := by
      intro h
      have := ((artin_mem _ _).mp h).1.1
      omega
    have he' : artinPartial (Y+2) = artinPartial Y -
        artinPartial Y / (((Y:ℝ)+2)*(Y+1)) := by
      rw [artinPartial,artinPartial,he,prod_insert hn,Nat.cast_add,Nat.cast_ofNat,
        show (Y:ℝ)+2-1=Y+1 by ring]
      ring
    rw [he']
    gcongr
    · exact artin_antitone hY
    · linarith
  · have he : artinPrimes (Y+2) = artinPrimes Y :=
      Subset.antisymm (fun p h => (hodd p h).resolve_right (fun e => hp (e ▸ h))) hs
    unfold artinPartial
    rw [he]
    exact sub_le_self _ (div_nonneg h27 (by positivity))


private theorem odd_bound (n : ℕ) :
    artinPartial 27 * (53/54) + artinPartial 27 / (2*((↑(27+2*n:ℕ):ℝ))) ≤
      artinPartial (27+2*n) := by
  induction n with
  | zero => norm_num; linarith
  | succ n ih =>
    let Y := 27+2*n
    have he : 27+2*(n+1) = Y+2 := by unfold Y; omega
    have hy : 27 ≤ Y := by unfold Y; omega
    have ho : Odd Y := Nat.odd_iff.mpr (by unfold Y; omega)
    have hpos : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
    have htel : artinPartial 27 / (2*(Y:ℝ)) =
        artinPartial 27 / (2*((Y:ℝ)+2)) + artinPartial 27 / (((Y:ℝ)+2)*Y) := by
      field_simp
    rw [he,Nat.cast_add,Nat.cast_ofNat]
    apply le_trans _ (partial_step Y hy ho)
    change artinPartial 27 * (53/54) + artinPartial 27 / (2*(Y:ℝ)) ≤ artinPartial Y at ih
    linarith

theorem artin_lower : 37/100 < artin := by
  apply artin_base.trans_le
  apply le_ciInf
  intro Y
  have h₁ := odd_bound Y
  have h₂ := partial_nonneg 27
  have h₃ := artin_antitone (show Y ≤ 27+2*Y by omega)
  exact (le_add_of_nonneg_right (by positivity)).trans (h₁.trans h₃)

end
end MooreDensity

