module

public import PartitionDefs
public import BoundaryVariance
public import PlusResidues

/-!
# Sparsity of a compatible partition with a nonsquare fixed part

The sign in the determinant residue chooses one of two prime
progressions. Exact first powers from that progression dividing q+1
are forbidden, apart from finitely many small primes.
-/

@[expose] public section
namespace MooreDensity
open Boundary Asymptotics Finset

theorem partition_progression (c : ℕ) (hc : Odd c) (hn : ¬IsSquare c) :
    ∃ d b : ℕ, 0 < d ∧ b.Coprime d ∧
      ∀ p : ℕ, p.Prime → p ≡ b [MOD d] → c < p →
        ¬IsSquare ((-1:ZMod p)^((c-1)/2) * c) := by
  rcases Nat.even_or_odd ((c-1)/2) with he|ho
  · obtain ⟨d,b,hd,hb,hp⟩ := plus_progression hc hn
    refine ⟨d,b,hd,hb,fun p h h' ht => ?_⟩
    rw [he.neg_one_pow,one_mul]
    exact hp p h h' ht
  · have h4 : 0 < 4*c := Nat.mul_pos (by decide) hc.pos
    refine ⟨4*c,4*c-1,h4,(Nat.coprime_self_sub_left h4).mpr (Nat.coprime_one_left _),?_⟩
    intro p hp he _
    let : Fact p.Prime := ⟨hp⟩
    rw [ho.neg_one_pow,neg_one_mul]
    exact minus_progression hc he

theorem partition_sparse (a c : ℕ) (ha : 0 < a) (hc : Odd c) (hn : ¬IsSquare c) :
    Sparse (fun m => partitionResidues a c (2*m)) := by
  obtain ⟨d,b,hd,hb,hp⟩ := partition_progression c hc hn
  let : NeZero d := ⟨hd.ne'⟩
  apply sparse_of_ap (a:=-1) (by decide) hb (a+c+2)
  intro m hm H p hpr he ht hdiv
  have hh : (↑(2*m-1:ℕ)-(-1:ℤ)).natAbs = 2*m := by
    rw [show ↑(2*m-1:ℕ)-(-1:ℤ) = ↑(2*m:ℕ) by omega,Int.natAbs_natCast]
  rw [hh] at hdiv
  exact hp p hpr he (by omega) (H p hpr (by omega) hdiv.1 hdiv.2
    (Nat.not_dvd_of_pos_of_lt ha (by omega)))

private theorem impossible {P : ℕ → Prop} (h : ∀ m, ¬P m) : Sparse P := by
  have he (X : ℕ) : selected P X = ∅ := by
    ext m
    simp [selected,h]
  unfold Sparse
  simp only [he,card_empty,Nat.cast_zero]
  exact isLittleO_zero _ _

theorem partition_sparse_bounded (T : ℕ) :
    Sparse (fun m => ∃ a ≤ T, 0 < a ∧ ∃ c ≤ a, Odd c ∧ ¬IsSquare c ∧
      partitionResidues a c (2*m)) := by
  let P := fun a c m => 0 < a ∧ Odd c ∧ ¬IsSquare c ∧ partitionResidues a c (2*m)
  have h (a c : ℕ) : Sparse (P a c) := by
    by_cases hh : 0 < a ∧ Odd c ∧ ¬IsSquare c
    · exact (partition_sparse a c hh.1 hh.2.1 hh.2.2).mono (fun m hm => hm.2.2.2)
    · apply impossible
      exact fun _ hm => hh ⟨hm.1,hm.2.1,hm.2.2.1⟩
  have hm (a : ℕ) := sparse_exists_lt (h a) (a+1)
  apply (sparse_exists_lt hm (T+1)).mono
  rintro m ⟨a,ha,ha',c,hc,hc',hn,hres⟩
  exact ⟨a,by omega,c,by omega,ha',hc',hn,hres⟩

end MooreDensity
