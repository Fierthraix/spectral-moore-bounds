module

public import ArtinDefs
public import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# The finite square exclusions in a shifted prime progression

Impose p² ∤ q+1 one prime at a time. The removed term remains a single
reduced progression with the extra prime square in its modulus.
-/

@[expose] public section
namespace MooreDensity
open Finset Real Filter
open scoped Topology
noncomputable section

private def siftAP (P : Finset ℕ) (m X : ℕ) :=
  X.primesLE.filter fun q => m ∣ q+1 ∧ ∀ p ∈ P, ¬p^2 ∣ q+1

private theorem shifted_modEq (m : ℕ) (hm : 0 < m) (q : ℕ) :
    q ≡ m-1 [MOD m] ↔ m ∣ q+1 := by
  have h0 : m ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  rw [← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    apply Nat.ModEq.trans _ h0
    simpa only [Nat.sub_add_cancel hm] using h.add_right 1
  · intro h
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel hm]
    exact h.trans h0.symm

private theorem emptyAP (m : ℕ) (hm : 0 < m) :
    Tendsto (fun X : ℕ => ((siftAP ∅ m X).card:ℝ) * log X / X)
      atTop (𝓝 (m.totient:ℝ)⁻¹) := by
  let : NeZero m := ⟨hm.ne'⟩
  have hc := (Nat.coprime_self_sub_left hm).mpr (Nat.coprime_one_left m)
  have he (X : ℕ) : siftAP ∅ m X =
      (Ioc 0 X).filter (fun p => p.Prime ∧ p ≡ m-1 [MOD m]) := by
    ext p
    simp only [siftAP,mem_filter,Nat.mem_primesLE,notMem_empty,false_implies,forall_const,
      and_true,mem_Ioc,shifted_modEq m hm]
    exact ⟨fun h => ⟨⟨h.1.2.pos,h.1.1⟩,h.1.2,h.2⟩,
      fun h => ⟨⟨h.1.2,h.2.1⟩,h.2.2⟩⟩
  simp only [he]
  simpa only [Function.comp_def,Nat.floor_natCast] using
    (Nat.tendsto_card_prime_modEq_mul_log_div_atTop hc).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))

private theorem insertAP (P : Finset ℕ) (p m X : ℕ) (hc : p.Coprime m) :
    ((siftAP (insert p P) m X).card:ℝ) =
      ((siftAP P m X).card:ℝ) - ((siftAP P (m*p^2) X).card:ℝ) := by
  have hs : siftAP P (m*p^2) X ⊆ siftAP P m X := by
    intro q hq
    obtain ⟨h,hd,hP⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨h,dvd_of_mul_right_dvd hd,hP⟩
  have he : siftAP (insert p P) m X = siftAP P m X \ siftAP P (m*p^2) X := by
    ext q
    simp only [siftAP,Finset.mem_sdiff,mem_filter,forall_mem_insert]
    constructor
    · rintro ⟨hq,hd,hp,hP⟩
      exact ⟨⟨hq,hd,hP⟩,fun h => hp (dvd_of_mul_left_dvd h.2.1)⟩
    · rintro ⟨⟨hq,hd,hP⟩,hnt⟩
      exact ⟨hq,hd,fun h => hnt ⟨hq,(hc.symm.pow_right 2).mul_dvd_of_dvd_of_dvd hd h,hP⟩,hP⟩
  rw [he,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]

private theorem siftAP_limit (P : Finset ℕ) (m : ℕ) (hm : 0 < m)
    (hP : ∀ p ∈ P, p.Prime ∧ p.Coprime m) :
    Tendsto (fun X : ℕ => ((siftAP P m X).card:ℝ) * log X / X)
      atTop (𝓝 ((m.totient:ℝ)⁻¹ * ∏ p ∈ P, (1 - 1/((p:ℝ)*(p-1))))) := by
  induction P using Finset.induction_on generalizing m with
  | empty => simpa only [prod_empty,mul_one] using emptyAP m hm
  | @insert p P hp ih =>
    obtain ⟨hpp,hcp⟩ := hP p (mem_insert_self _ _)
    have hQ (q) (hq : q ∈ P) := hP q (mem_insert_of_mem hq)
    have hQ' (q) (hq : q ∈ P) : q.Prime ∧ q.Coprime (m*p^2) := by
      obtain ⟨hqp,hqm⟩ := hQ q hq
      have hqp' : q.Coprime p := (Nat.coprime_primes hqp hpp).mpr
        (by rintro rfl; exact hp hq)
      exact ⟨hqp,hqm.mul_right (hqp'.pow_right 2)⟩
    have h := (ih m hm hQ).sub (ih (m*p^2) (Nat.mul_pos hm (pow_pos hpp.pos _)) hQ')
    simp only [insertAP P p m _ hcp,sub_mul,sub_div]
    rw [prod_insert hp]
    rw [Nat.totient_mul (hcp.symm.pow_right 2),Nat.totient_prime_pow hpp (by decide),
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpp.pos, Nat.cast_one] at h
    simp only [show 2-1=1 by rfl,pow_one,mul_inv] at h
    convert h using 2
    rw [one_div,mul_inv]
    ring

theorem artin_finite (Y : ℕ) :
    Tendsto (fun X : ℕ => ((artinSet Y X).card:ℝ) * log X / X)
      atTop (𝓝 (artinPartial Y)) := by
  have hP (p) (hp : p ∈ artinPrimes Y) : p.Prime ∧ p.Coprime 4 := by
    obtain ⟨h,hl⟩ := mem_filter.mp hp
    have hpp := (Nat.mem_primesLE.mp h).2
    exact ⟨hpp,((Nat.coprime_primes hpp Nat.prime_two).mpr hl.ne').pow_right 2⟩
  have he (X : ℕ) : artinSet Y X = siftAP (artinPrimes Y) 4 X := by
    ext q
    simp only [artinSet,siftAP,mem_filter,show q%4=3 ↔ 4 ∣ q+1 by omega]
  have h := siftAP_limit (artinPrimes Y) 4 (by decide) hP
  simpa only [he,artinPartial,show (4:ℕ).totient = 2 by decide,Nat.cast_ofNat,one_div] using h

end
end MooreDensity

