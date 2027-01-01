module

public import CellArithmetic
public import CellGraph
public import OrbitCells

/-!
# Intermediate graphs have faithful action on their classes at almost all prime predecessors
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open SharpMoore SharpMoore.General SimpleGraph MooreGap
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k a : ℕ}

/-- A compatible partition of an intermediate graph has both square cell size
and a square number of cells in each class. -/
theorem cell_squares (h : Restricted k) (hclean : cleanSquares k) (hke : Even k)
    (hc : G.Connected) (hg : G.IsRegularOfDegree k)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt k))
    (ha : 1 < a) (hu : a < k-1) (hn : Fintype.card V = 2*(k*(k-1)+a))
    {c r : ℕ} (he : a=c*r) (D : CompatibleCells G r) :
    IsSquare c ∧ IsSquare r := by
  have hk := h.1
  have hn' : 2*(k*(k-1)+a) ∈ sortedOrders k (Real.sqrt k) := by
    rw [sorted_eq (by omega)]
    exact ⟨V,inferInstance,G,inferInstance,hc,hg,hs,hn⟩
  obtain ⟨ho,_,hd⟩ := intermediate_size h ha hu hn'
  exact cell_arithmetic h hclean ha hu hn' he
    (compatible_residues G hk hg hs hn (by omega) (odd_block_count hke ho hd)
      (ho.of_dvd_nat ⟨r,he⟩) he D)

/-- Every class-preserving automorphism is the identity. -/
theorem class_faithful (h : Restricted k) (hclean : cleanSquares k) (hke : Even k)
    (hc : G.Connected) (hg : G.IsRegularOfDegree k)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt k))
    (ha : 1 < a) (hu : a < k-1) (hn : Fintype.card V = 2*(k*(k-1)+a))
    (g : G ≃g G) (hfix : ∀ i, g i ∈ twins G i) :
    ∀ i, g i = i := by
  have hk := h.1
  have hv : 2*(k:ℝ)*((k:ℝ)-1) < Fintype.card V := by
    rw [mul_assoc,← Nat.cast_one (R:=ℝ),← Nat.cast_sub (by omega : 1 ≤ k)]
    exact_mod_cast (show 2*(k*(k-1)) < Fintype.card V by omega)
  have H : Setup G k (Real.sqrt k) :=
    ⟨hg,hs,hv,by omega,Real.sq_sqrt (by positivity),Real.sqrt_pos.mpr (by positivity)⟩
  by_contra! hne
  obtain ⟨p,hp,⟨D⟩⟩ := orbit_cells H hc g hfix hne
  let i := Classical.arbitrary V
  obtain ⟨z,_,_,_,hz,ht⟩ := defect H (Or.inr hk) i
  have he : z=a := by omega
  have hd := D.dvd_card H i
  rw [ht i,he] at hd
  obtain ⟨c,hce⟩ := hd
  have he' : a=c*p := by rw [hce,mul_comm]
  obtain ⟨r,hr⟩ := (cell_squares h hclean hke hc hg hs ha hu hn he' D).2
  have hpr := (Nat.dvd_prime hp).mp (show r ∣ p by rw [hr]; exact dvd_mul_right _ _)
  rcases hpr with rfl|rfl
  · exact hp.ne_one (by simpa using hr)
  · have := hp.two_le
    nlinarith

/-- No compatible proper grouping when the class size is a prime square. -/
theorem cell_prime_square (h : Restricted k) (hclean : cleanSquares k) (hke : Even k)
    (hc : G.Connected) (hg : G.IsRegularOfDegree k)
    (hs : SecondAtMost (G.adjMatrix ℝ) (Real.sqrt k))
    {p : ℕ} (hp : p.Prime) (hu : p^2 < k-1)
    (hn : Fintype.card V = 2*(k*(k-1)+p^2))
    {c r : ℕ} (he : p^2=c*r) (D : CompatibleCells G r) :
    r=1 ∨ r=p^2 := by
  have hp2 := hp.two_le
  obtain ⟨⟨u,hu'⟩,⟨v,hv'⟩⟩ :=
    cell_squares h hclean hke hc hg hs (by nlinarith) hu hn he D
  have hsq : p^2 = (u*v)^2 := by rw [he,hu',hv']; ring
  have heq : p=u*v := by
    rcases lt_trichotomy p (u*v) with hlt|heq|hgt
    · exact False.elim ((Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)).ne hsq)
    · exact heq
    · exact False.elim ((Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0)).ne hsq.symm)
  rcases (Nat.dvd_prime hp).mp (show v ∣ p by rw [heq]; exact dvd_mul_left _ _) with h₁|h₁
  · exact Or.inl (by rw [hv',h₁,mul_one])
  · exact Or.inr (by rw [hv',h₁,sq])

open Filter
open scoped Topology

/-- Directly stated with the ordered eigenvalue and all intermediate graphs. -/
def FaithfulAt (k : ℕ) : Prop :=
  ∀ (a : ℕ), 1<a → a<k-1 →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (hn : 1 < Fintype.card V), G.Connected → G.IsRegularOfDegree k →
        (adjHermitian G).eigenvalues₀ ⟨1,hn⟩ ≤ Real.sqrt k →
        Fintype.card V = 2*(k*(k-1)+a) →
        ∀ g : G ≃g G, (∀ i, g i ∈ twins G i) → ∀ i, g i = i

theorem faithful_density :
    Tendsto (primeRatio (fun q => FaithfulAt (q+1))) atTop (𝓝 1) := by
  apply complement_density
  apply negligible_of_upper
  have hlim : limsup (primeRatio (fun q => ¬cleanSquares (q+1))) atTop = 0 :=
    Tendsto.limsup_eq unclean_negligible
  rw [← hlim]
  apply transfer_upper
  intro q hp h _ hn hclean
  apply hn
  intro a ha hu W fw dw G dg hn hc hg he hs g hfix
  have := hc.nonempty
  have hk := h.1
  have heven : Even (q+1) := by
    have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    rw [Nat.even_iff]
    omega
  exact class_faithful h hclean heven hc hg
    ((second_iff_sorted (reg_graph G hg) (adjHermitian G) hn (upper_regular G hg)).mpr he)
    ha hu hs g hfix

end
end MooreDensity

