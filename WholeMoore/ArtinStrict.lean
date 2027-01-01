module

public import ArtinValue
import all Artin509
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A tighter certified lower bound on the Artin product

An integer inequality checks all primes through 509 in the kernel.
The remaining odd factors are bounded by a telescoping series.
-/

@[expose] public section
noncomputable section
namespace MooreDensity
open Finset Filter
open scoped Topology

private theorem artin_mem (p Y : ℕ) :
    p ∈ artinPrimes Y ↔ (p ≤ Y ∧ p.Prime) ∧ 2 < p := by
  rw [artinPrimes,mem_filter,Nat.mem_primesLE]

private theorem partial_nonneg (Y : ℕ) : 0 ≤ artinPartial Y :=
  le_trans (by linarith [artin_lower] : (0:ℝ) ≤ artin) (artin_antitone.le_of_tendsto artin_limit Y)

private theorem base_bound (N : ℕ)
    (hn : 37368 * 2 * 1018 * bottomTerm N < 100000 * 1017 * topTerm N) :
    37368/100000 < artinPartial N * (1017/1018) := by
  have hp : 0 < bottomTerm N := by
    apply prod_pos
    intro p h
    have := ((artin_mem p N).mp h).2
    exact Nat.mul_pos (by omega) (by omega)
  have he : artinPartial N = (1/2:ℝ) * ((topTerm N:ℝ) / (bottomTerm N:ℝ)) := by
    rw [artinPartial,topTerm,bottomTerm,Nat.cast_prod,Nat.cast_prod,← prod_div_distrib]
    congr 1
    apply prod_congr rfl
    intro p h
    have h2 := ((artin_mem p N).mp h).2
    have h1 : 1 ≤ p*(p-1) := Nat.mul_pos (by omega) (by omega)
    have h3 : 1 < (p:ℝ) := by exact_mod_cast (show 1<p by omega)
    have h4 : 0 < (p:ℝ)-1 := by linarith
    rw [Nat.cast_sub h1,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
    field_simp
  rw [he]
  have h : (37368:ℝ) * 2 * 1018 * bottomTerm N < 100000 * 1017 * topTerm N := by
    exact_mod_cast hn
  field_simp
  linarith

private theorem partial_step (Y : ℕ) (hY : 509 ≤ Y) (ho : Odd Y) :
    artinPartial Y - artinPartial 509 / (((Y:ℝ)+2)*Y) ≤ artinPartial (Y+2) := by
  have hpos : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have h509 := partial_nonneg 509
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
    exact sub_le_self _ (div_nonneg h509 (by positivity))


private theorem odd_bound (n : ℕ) :
    artinPartial 509 * (1017/1018) + artinPartial 509 / (2*((↑(509+2*n:ℕ):ℝ))) ≤
      artinPartial (509+2*n) := by
  induction n with
  | zero => norm_num; linarith
  | succ n ih =>
    let Y := 509+2*n
    have he : 509+2*(n+1) = Y+2 := by unfold Y; omega
    have hy : 509 ≤ Y := by unfold Y; omega
    have ho : Odd Y := Nat.odd_iff.mpr (by unfold Y; omega)
    have hpos : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
    have htel : artinPartial 509 / (2*(Y:ℝ)) =
        artinPartial 509 / (2*((Y:ℝ)+2)) + artinPartial 509 / (((Y:ℝ)+2)*Y) := by
      field_simp
    rw [he,Nat.cast_add,Nat.cast_ofNat]
    apply le_trans _ (partial_step Y hy ho)
    change artinPartial 509 * (1017/1018) + artinPartial 509 / (2*(Y:ℝ)) ≤ artinPartial Y at ih
    linarith

theorem artin_strict : 37368/100000 < artin := by
  apply (base_bound 509 check509).trans_le
  apply le_ciInf
  intro Y
  have h₁ := odd_bound Y
  have h₂ := partial_nonneg 509
  have h₃ := artin_antitone (show Y ≤ 509+2*Y by omega)
  exact (le_add_of_nonneg_right (by positivity)).trans (h₁.trans h₃)
end MooreDensity
end
