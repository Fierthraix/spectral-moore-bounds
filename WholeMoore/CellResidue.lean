module

public import CellMatrix
public import PartitionDefs
public import RankLift
public import Augment

/-! The signed discriminant on class-wise contrasts of cells. -/

@[expose] public section

namespace MooreDensity.Cells

open Matrix SharpMoore SharpMoore.General

variable {I A J : Type} [Fintype I] [Fintype A] [Fintype J]
    [DecidableEq I] [DecidableEq A] [DecidableEq J] {k a c r p : ℕ}

private theorem projected (D : Incidence I A k a) (M : Matrix J J ℤ) (S T : Matrix A J ℤ)
    (he : a = c*r) (hN : Mᵀ * M = (k:ℤ) • 1 + Sᵀ * ((r:ℤ) • (unity A A - 1)) * S)
    (hT : T * M = D.Q * S) (hTT : T * Tᵀ = (c:ℤ) • 1) [Fact p.Prime]
    (hc : (c:ZMod p) ≠ 0) (hk : (k:ZMod p) = 0) (h : ℕ)
    (hd : Fintype.card J + Fintype.card A = 2*h)
    (hw : h ≤ (fromRows (M.map (Int.castRingHom (ZMod p)))
      (S.map (Int.castRingHom (ZMod p)))).rank) :
    IsSquare ((-1 : ZMod p)^h * (-(c : ZMod p))^Fintype.card A) := by
  let f := Int.castRingHom (ZMod p)
  let C : Matrix A A ℤ := (r:ℤ) • (unity A A - 1)
  have hf : f (k:ℤ) = 0 := (Int.cast_natCast k).trans hk
  have hfc : f (c:ℤ) = (c:ZMod p) := Int.cast_natCast c
  have hQ : D.Qᵀ * D.Q = (k:ℤ) • 1 + (c:ℤ) • C := by
    rw [D.quotient]
    unfold C
    rw [he,Nat.cast_mul,mul_smul]
  apply projected_square (M.map f) (S.map f) (T.map f) (D.Q.map f) (C.map f)
    (c:ZMod p) h hd hw _ _ _ _ hc
  · rw [← transpose_map,← Matrix.map_mul,hN,Matrix.map_add f (map_add f),
      Matrix.map_smul' f _ _ (map_mul f),hf,zero_smul,zero_add,Matrix.map_mul,
      Matrix.map_mul,transpose_map]
  · rw [← Matrix.map_mul,hT,Matrix.map_mul]
  · rw [← transpose_map,← Matrix.map_mul,hTT,Matrix.map_smul' f _ _ (map_mul f),
      hfc,Matrix.map_one f (map_zero f) (map_one f)]
  · rw [← transpose_map,← Matrix.map_mul,hQ,Matrix.map_add f (map_add f),
      Matrix.map_smul' f _ _ (map_mul f),hf,zero_smul,zero_add,
      Matrix.map_smul' f _ _ (map_mul f),hfc]

private theorem strip [Fact p.Prime] {x : ZMod p} {b : ℕ} (hb : Odd b)
    (hs : IsSquare (x^b)) : IsSquare x := by
  by_cases h : x = 0
  · rw [h]
    exact ⟨0,by simp⟩
  obtain ⟨m,rfl⟩ := hb
  obtain ⟨y,hy⟩ := hs
  refine ⟨y/x^m,?_⟩
  rw [div_mul_div_comm,← hy,pow_succ,mul_comm 2 m,pow_mul,sq]
  field_simp

private theorem signed [Fact p.Prime] {b : ℕ} (hb : Odd b)
    (hs : IsSquare ((-1:ZMod p)^(((c-1)/2+1)*b) * (-(c:ZMod p))^b)) :
    IsSquare ((-1:ZMod p)^((c-1)/2) * c) := by
  rw [pow_mul,← mul_pow,pow_succ] at hs
  apply strip hb
  convert hs using 2
  ring

theorem partition (D : Incidence I A k a) (B C : Matrix J I ℤ) (R U : Matrix I J ℤ)
    (S T : Matrix A J ℤ)
    (hR : B * R = 1) (hU : C * U = 1)
    (hB : B * Bᵀ = (r:ℤ) • 1) (hC : C * Cᵀ = (r:ℤ) • 1)
    (hS : D.S = S * B) (hT : D.T = T * C)
    (hbal : Cᵀ * C * D.N = D.N * (Bᵀ * B))
    (he : a = c*r) (hr : 0 < r) (hb : Odd (Fintype.card A))
    (hc : Odd c) (hd : Fintype.card J = Fintype.card A * c) :
    partitionResidues a c k := by
  obtain ⟨M,h1,h2⟩ := compress B C R U D.N hR hU hbal
  obtain ⟨hN,hQ⟩ := cell_gram D B C R S T M hR hB hS hT h1 h2
  have h1' : D.swap.N * Cᵀ = Bᵀ * Mᵀ := by
    simpa only [Incidence.swap, transpose_mul] using congrArg Matrix.transpose h2
  have h2' : B * D.swap.N = Mᵀ * C := by
    simpa only [Incidence.swap, transpose_mul,transpose_transpose] using congrArg Matrix.transpose h1
  obtain ⟨hN',hQ'⟩ := cell_gram D.swap C B U T S Mᵀ hU hC hT hS h1' h2'
  have hSS := normalize D he hr B S hB hS
  have hTT := normalize D.swap he hr C T hC hT
  have hR' : S * (B * D.R) = 1 := by rw [← Matrix.mul_assoc,← hS,D.S_inv]
  have hU' : T * (C * D.U) = 1 := by rw [← Matrix.mul_assoc,← hT,D.T_inv]
  let h := ((c-1)/2+1)*Fintype.card A
  have hd' : Fintype.card J + Fintype.card A = 2*h := by
    have he' : c+1 = 2*((c-1)/2+1) := by obtain ⟨l,hl⟩ := hc; omega
    rw [hd]
    unfold h
    nlinarith [congrArg (fun u => Fintype.card A * u) he']
  intro p hp _ hpk hpk' hpa
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := hpk
  have hu' : ¬p ∣ u := by
    intro hu'
    apply hpk'
    rw [hu,sq]
    exact Nat.mul_dvd_mul_left p hu'
  have hpu : (p:ℤ)*u = k := by exact_mod_cast hu.symm
  have huZ : ((u:ℤ):ZMod p) ≠ 0 := by
    rw [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
    exact hu'
  have hkZ : (k:ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 ⟨u,hu⟩
  have hcZ : (c:ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun hpc => hpa (he.symm ▸ dvd_mul_of_dvd_left hpc r)
  have hbound := stack_rank_lift M S T ((r:ℤ) • (unity A A - 1)) D.Q (B * D.R) (C * D.U)
    u huZ hR' hU' (by rw [hpu,hN]) hQ
  apply signed hb
  by_cases hw : h ≤ (fromRows (M.map (Int.castRingHom (ZMod p)))
      (S.map (Int.castRingHom (ZMod p)))).rank
  · exact projected D M S T he hN hQ hTT hcZ hkZ h hd' hw
  · exact projected D.swap Mᵀ T S he hN' hQ' hSS hcZ hkZ h hd' (by omega)

end MooreDensity.Cells
