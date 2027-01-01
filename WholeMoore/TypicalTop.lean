module

public import FixedVariance
public import TopOrders
public import GeneralObstruction
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Existence of the maximum and avoidance of the top order

A complete graph witnesses nonemptiness in every degree. At the top order
the first incidence residue restricts the exact prime divisors of k.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox

open SimpleGraph Matrix MooreGap SharpMoore SharpMoore.General ProjectiveMoore

theorem clique_attainable (k : ℕ) (b : ℝ) (hb : -1 ≤ b) :
    k+1 ∈ attainable k b := by
  let V := Fin (k+1)
  refine ⟨V,inferInstance,completeGraph V,inferInstance,connected_top,?_,?_,Fintype.card_fin _⟩
  · intro i
    have he : (completeGraph V).neighborFinset i = Finset.univ.erase i := by
      ext j
      simp [eq_comm]
    rw [← card_neighborFinset_eq_degree,he,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel]
  · intro v x hv hz he
    let J : Matrix V V ℝ := Matrix.of fun _ _ => 1
    have hA : (completeGraph V).adjMatrix ℝ = J - 1 := by
      change (⊤ : SimpleGraph V).adjMatrix ℝ = J-1
      rw [adjMatrix_top]
      ext i j
      simp only [J,of_apply,Matrix.sub_apply,Matrix.one_apply]
      split <;> simp
    have hJ : J *ᵥ v = 0 := by
      ext i
      simp [J,mulVec,dotProduct,hz]
    rw [hA,sub_mulVec,one_mulVec,hJ,zero_sub,← neg_one_smul ℝ v] at he
    have hex : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    obtain ⟨i,hi⟩ := hex
    have hx : (-1:ℝ)=x := mul_right_cancel₀ hi (congrFun he i)
    exact hx ▸ hb

theorem sorted_maximum {k : ℕ} (hk : 17 ≤ k) :
    ∃ n, IsGreatest (sortedOrders k (Real.sqrt k)) n := by
  rw [sorted_eq (by omega)]
  have hn : (attainable k (Real.sqrt k)).Nonempty :=
    ⟨k+1,clique_attainable k _ (le_trans (by norm_num : (-1:ℝ) ≤ 0) (Real.sqrt_nonneg _))⟩
  have hb : BddAbove (attainable k (Real.sqrt k)) := by
    refine ⟨2*k^2,?_⟩
    rintro _ ⟨V,hV,G,hG,hc,hg,hs,rfl⟩
    have := hc.nonempty
    exact square_root_order G k (by omega) hg hs
  exact ⟨_,Nat.sSup_mem hn hb,fun _ h => le_csSup hb h⟩

private theorem top_test {k : ℕ} (hk : 17 ≤ k)
    (hm : IsGreatest (sortedOrders k (Real.sqrt k)) (2*k^2)) :
    Tests k k k := by
  have hk' : k*(k-1)+k = k^2 := by rw [← mul_add_one,Nat.sub_add_cancel (by omega),sq]
  rw [sorted_eq (by omega)] at hm
  obtain ⟨V,hV,G,hG,hc,hg,hs,hn⟩ := hm.1
  have := hc.nonempty
  obtain ⟨a,_,_,_,ha,D⟩ := near_tests G (by omega) (.inr hk) hg hs (by omega)
  have he : a=k := by omega
  subst a
  rwa [Nat.mul_div_cancel_left _ (by omega : 0 < k),Nat.sub_add_cancel (by omega : 1 ≤ k)] at D

theorem typical_top : DensityZero (fun k => (k%4=1 ∨ k%4=2) ∧ 17 ≤ k ∧
    IsGreatest (sortedOrders k (Real.sqrt k)) (2*k^2)) := by
  apply zero_of_ap (by decide : Nat.Coprime 3 4) 2
  rintro k ⟨hr,hk,hm⟩ p hp hap _ ⟨hd,hu⟩
  let : Fact p.Prime := ⟨hp⟩
  have h3 : p%4=3 := hap
  have hmod : (k*(k+1))%4=2 := by
    rw [Nat.mul_mod,Nat.add_mod]
    rcases hr with h|h <;> rw [h]
  let m := k*(k+1)/2
  have hodd : Odd m := by rw [Nat.odd_iff]; unfold m; omega
  have he : k*(k-1)+k+k = 2*m := by
    rw [← mul_add_one,Nat.sub_add_cancel (by omega : 1 ≤ k),← mul_add_one]
    unfold m
    omega
  have hkp : (k:ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  obtain ⟨u,hu'⟩ := hd
  have hn : ¬p ∣ u := by
    intro h
    apply hu
    rw [hu',sq]
    exact Nat.mul_dvd_mul_left _ h
  have hpu : (p:ℤ)*u=k := by exact_mod_cast hu'.symm
  have hn' : ((u:ℤ):ZMod p) ≠ 0 := by
    rwa [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
  have hs := ((top_test hk hm).residue p u m he hpu hn').1
  rw [hodd.neg_one_pow,hkp,sub_zero,mul_one] at hs
  exact ZMod.exists_sq_eq_neg_one_iff.mp hs h3

end MooreDensity.DetBox
end
