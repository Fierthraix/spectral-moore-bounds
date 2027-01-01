module

public import TopOrders
public import ArtinDefs

/-!
# Almost all prime predecessors, with a sharper conclusion when the odd part is squarefree
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open SharpMoore.General MooreGeometry Filter
open scoped Classical Topology

variable {k n : ℕ}

theorem no_odd_square {a : ℕ} (hf : oddFree k) (ha : 1 < a) (ho : Odd a)
    (hs : IsSquare a) (hd : a ∣ k) : False := by
  obtain ⟨r,hr⟩ := hs
  obtain ⟨p,hp,hpr⟩ := Nat.exists_prime_and_dvd
    (show r ≠ 1 by intro he; rw [hr,he,one_mul] at ha; omega)
  have hp' : 2 < p := by
    have hpo := ho.of_dvd_nat (show p ∣ a by rw [hr]; exact dvd_mul_of_dvd_left hpr _)
    have := Nat.odd_iff.mp hpo
    have := hp.two_le
    omega
  apply hf p hp hp'
  apply dvd_trans _ hd
  rw [hr,← sq]
  exact pow_dvd_pow_of_dvd hpr 2

theorem Exact.no_plane (h : Exact k) : ¬ AffineBlocks k := by
  intro hf
  have hm := h.2 (Real.sqrt k) (Real.sqrt_le_sqrt (by linarith)) le_rfl
  exact (plane_lt_top h.1).not_ge (hm.2 ((sorted_top h.1).mpr hf).1)

theorem Restricted.exact_of_no_plane (h : Restricted k) (hf : oddFree k)
    (hp : ¬AffineBlocks k) : Exact k := by
  refine ⟨h.1,fun b hl hu => ?_⟩
  rcases hu.eq_or_lt with rfl|hlt
  · obtain ⟨n,hn⟩ := h.maximum
    rcases h.shape hn with rfl|rfl|⟨a,ha,_,ho,hs,hd,_⟩
    · exact False.elim (hp ((sorted_top h.1).mp hn))
    · exact hn
    · exact False.elim (no_odd_square hf ha ho hs hd)
  · exact h.below hl hlt

/-- Either an exact interval at the lower value, or a jump at the right endpoint
to the affine-plane order. The latter occurs exactly when such a plane exists. -/
def Dichotomy (k : ℕ) : Prop :=
  17 ≤ k ∧ (Exact k ↔ ¬AffineBlocks k) ∧
  (IsGreatest (sortedOrders k (Real.sqrt k)) (2*k^2) ↔ AffineBlocks k) ∧
  (∀ b : ℝ, Real.sqrt ((k:ℝ)-1) ≤ b → b < Real.sqrt k →
    IsGreatest (sortedOrders k b) (planeSize k))

theorem Exact.dichotomy (h : Exact k) : Dichotomy k :=
  ⟨h.1,⟨fun _ => h.no_plane,fun _ => h⟩, sorted_top h.1,
    fun b hl hu => h.2 b hl hu.le⟩

theorem Restricted.dichotomy (h : Restricted k) (hf : oddFree k) : Dichotomy k :=
  ⟨h.1,⟨Exact.no_plane,h.exact_of_no_plane hf⟩,sorted_top h.1,fun _ => h.below⟩

end
end MooreDensity

