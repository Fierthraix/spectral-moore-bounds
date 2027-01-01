module

public import ArtinValue
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Identify the limiting density with the unordered Artin Euler product. -/

@[expose] public section
namespace MooreDensity
open Finset Filter
open scoped Topology
noncomputable section

private def localFactor (p : ℕ) : ℝ := 1 - 1/((p:ℝ)*((p:ℝ)-1))

private def finiteEuler (S : Finset Nat.Primes) : ℝ := ∏ p ∈ S, localFactor p

private theorem factor_range (p : Nat.Primes) : 0 ≤ localFactor p ∧ localFactor p ≤ 1 := by
  have h : 2 ≤ ((p:ℕ):ℝ) := by exact_mod_cast p.property.two_le
  have h₁ : 0 < ((p:ℕ):ℝ) := by linarith
  have h₂ : 0 < ((p:ℕ):ℝ)-1 := by linarith
  unfold localFactor
  constructor
  · field_simp
    nlinarith
  · exact sub_le_self _ (by positivity)

private theorem euler_antitone : Antitone finiteEuler :=
  fun _ _ h => prod_le_prod_of_subset_of_le_one₀ h
    (fun p _ => (factor_range p).1) (fun p _ _ => (factor_range p).2)

private def initial (Y : ℕ) : Finset Nat.Primes :=
  (insert 2 (artinPrimes Y)).subtype Nat.Prime

private theorem euler_initial (Y : ℕ) : finiteEuler (initial Y) = artinPartial Y := by
  have h (p : ℕ) (hp : p ∈ insert 2 (artinPrimes Y)) : p.Prime := by
    rcases mem_insert.mp hp with rfl|h
    · exact Nat.prime_two
    · exact (Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  have hn : 2 ∉ artinPrimes Y := fun h => lt_irrefl (2:ℕ) (mem_filter.mp h).2
  refine (prod_subtype_of_mem localFactor h).trans ?_
  rw [prod_insert hn]
  rw [show localFactor 2 = 1/2 by norm_num [localFactor]]
  rfl

private theorem cofinal (S : Finset Nat.Primes) :
    S ⊆ initial (S.sup (fun p => p.val)) := by
  intro p hp
  apply (mem_subtype (p := Nat.Prime) (s := insert 2 (artinPrimes _)) (a := p)).mpr
  rw [mem_insert]
  rcases eq_or_lt_of_le p.property.two_le with h|h
  · exact Or.inl h.symm
  · exact Or.inr (mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨le_sup (f := fun q : Nat.Primes => q.val) hp,p.property⟩,h⟩)

theorem artin_hasProd :
    HasProd (fun p : Nat.Primes => 1 - 1 / (((p:ℕ):ℝ) * (((p:ℕ):ℝ)-1))) artin := by
  have hb : BddBelow (Set.range finiteEuler) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨S,rfl⟩
    exact prod_nonneg (fun p _ => (factor_range p).1)
  have hb' : BddBelow (Set.range artinPartial) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨Y,rfl⟩
    rw [← euler_initial]
    exact prod_nonneg (fun p _ => (factor_range p).1)
  have he : artin = ⨅ S, finiteEuler S := by
    apply le_antisymm
    · refine le_ciInf (fun S => ?_)
      have h := euler_antitone (cofinal S)
      rw [euler_initial] at h
      exact (ciInf_le hb' _).trans h
    · refine le_ciInf (fun Y => ?_)
      rw [← euler_initial]
      exact ciInf_le hb _
  rw [he]
  exact tendsto_atTop_ciInf euler_antitone hb

theorem artin_product :
    artin = ∏' p : Nat.Primes, (1 - 1 / (((p:ℕ):ℝ) * (((p:ℕ):ℝ)-1))) :=
  artin_hasProd.tprod_eq.symm

end
end MooreDensity

