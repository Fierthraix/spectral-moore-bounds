module

public import SquareDefs
public import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# The finite progression calculation for a prescribed odd square

When a sieving prime p divides d, the extra excluded square divides the
remaining quotient at relative frequency 1/p². At all other primes its
relative frequency is 1/(p(p−1)). This distinction produces the factors
in squareFactor.
-/

@[expose] public section
namespace MooreDensity
open Finset Real Filter
open scoped Topology
noncomputable section

namespace SquareFinite

private def candidates (P : Finset ℕ) (d X : ℕ) :=
  X.primesLE.filter fun q => q%4=3 ∧ d^2 ∣ q+1 ∧ ∀ p ∈ P, ¬ (d*p)^2 ∣ q+1

private def cost (d p : ℕ) : ℝ :=
  if p ∣ d then (p:ℝ)^2 else (p:ℝ)*(p-1)

private theorem totient_step (d p : ℕ) (hp : p.Prime) :
    (↑((d*p)^2).totient : ℝ) = ((d^2).totient:ℝ) * cost d p := by
  rw [mul_pow,cost]
  split
  next hd =>
    have hd' : p ∣ d^2 := dvd_pow hd (by decide)
    rw [mul_comm (d^2),pow_two p,mul_assoc,Nat.totient_mul_of_dvd (dvd_mul_right _ _),
      Nat.totient_mul_of_dvd hd',Nat.cast_mul,Nat.cast_mul]
    ring
  next hd =>
    have hc := (hp.coprime_iff_not_dvd.mpr hd).symm
    rw [Nat.totient_mul ((hc.pow_left 2).pow_right 2),Nat.totient_prime_pow hp (by decide),
      Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hp.pos,Nat.cast_one,show 2-1=1 by rfl,pow_one]

private theorem shifted_congr (m : ℕ) (hm : 0 < m) (q : ℕ) :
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

private theorem base (d : ℕ) (hd : Odd d) :
    Tendsto (fun X : ℕ => ((candidates ∅ d X).card:ℝ) * log X / X)
      atTop (𝓝 ((1/2) / ((d^2).totient:ℝ))) := by
  have hm : 0 < 4*d^2 := Nat.mul_pos (by decide) (pow_pos hd.pos _)
  let : NeZero (4*d^2) := ⟨hm.ne'⟩
  have hc := (Nat.coprime_self_sub_left hm).mpr (Nat.coprime_one_left _)
  have hc4 : Nat.Coprime 4 (d^2) := ((Nat.coprime_two_left.mpr hd).pow_left 2).pow_right 2
  have he (X : ℕ) : candidates ∅ d X =
      (Ioc 0 X).filter (fun p => p.Prime ∧ p ≡ 4*d^2-1 [MOD 4*d^2]) := by
    ext p
    simp only [candidates,mem_filter,Nat.mem_primesLE,notMem_empty,false_implies,forall_const,
      and_true,mem_Ioc,shifted_congr _ hm,show p%4=3 ↔ 4 ∣ p+1 by omega]
    exact ⟨fun h => ⟨⟨h.1.2.pos,h.1.1⟩,h.1.2,hc4.mul_dvd_of_dvd_of_dvd h.2.1 h.2.2⟩,
      fun h => ⟨⟨h.1.2,h.2.1⟩,dvd_of_mul_right_dvd h.2.2,dvd_of_mul_left_dvd h.2.2⟩⟩
  have ht := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop hc).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  rw [Nat.totient_mul hc4,show (4:ℕ).totient=2 by decide,Nat.cast_mul,Nat.cast_ofNat] at ht
  simpa only [he,Function.comp_def,Nat.floor_natCast,div_eq_mul_inv,one_mul,mul_inv] using ht

private theorem joint {d p r n : ℕ} (hd : 0 < d) (hc : p.Coprime r)
    (h₁ : (d*p)^2 ∣ n) (h₂ : (d*r)^2 ∣ n) : (d*p*r)^2 ∣ n := by
  rw [mul_pow] at h₁ h₂
  have hd' : 0 < d^2 := pow_pos hd _
  obtain ⟨m,rfl⟩ := dvd_of_mul_right_dvd h₁
  rw [mul_assoc,mul_pow,mul_pow]
  exact mul_dvd_mul_left _ (((hc.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mul_dvd_mul_left hd' h₁) (Nat.dvd_of_mul_dvd_mul_left hd' h₂))

private theorem insertCount (P : Finset ℕ) (p d X : ℕ) (hd : Odd d)
    (hc : ∀ r ∈ P, p.Coprime r) :
    ((candidates (insert p P) d X).card:ℝ) =
      ((candidates P d X).card:ℝ) - ((candidates P (d*p) X).card:ℝ) := by
  have hs : candidates P (d*p) X ⊆ candidates P d X := by
    intro q hq
    obtain ⟨h,h4,hdp,hP⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨h,h4,?_,fun r hr hd' => hP r hr (joint hd.pos (hc r hr) hdp hd')⟩
    rw [mul_pow] at hdp
    exact dvd_of_mul_right_dvd hdp
  have he : candidates (insert p P) d X = candidates P d X \ candidates P (d*p) X := by
    ext q
    simp only [candidates,Finset.mem_sdiff,mem_filter,forall_mem_insert]
    constructor
    · rintro ⟨hq,h4,hd,hp,hP⟩
      exact ⟨⟨hq,h4,hd,hP⟩,fun h => hp h.2.2.1⟩
    · rintro ⟨⟨hq,h4,hd,hP⟩,hnt⟩
      refine ⟨hq,h4,hd,fun h => hnt ⟨hq,h4,h,?_⟩,hP⟩
      intro r hr hmul
      rw [mul_right_comm d p r,mul_pow] at hmul
      exact hP r hr (dvd_of_mul_right_dvd hmul)
  rw [he,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]

private theorem finite (P : Finset ℕ) (d : ℕ) (hd : Odd d)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) :
    Tendsto (fun X : ℕ => ((candidates P d X).card:ℝ) * log X / X)
      atTop (𝓝 (((1/2) / ((d^2).totient:ℝ)) * ∏ p ∈ P, (1 - 1/cost d p))) := by
  induction P using Finset.induction_on generalizing d with
  | empty => simpa only [prod_empty,mul_one] using base d hd
  | @insert p P hp ih =>
    obtain ⟨hpp,hpg⟩ := hP p (mem_insert_self _ _)
    have hQ (q) (hq : q ∈ P) := hP q (mem_insert_of_mem hq)
    have hc (r) (hr : r ∈ P) : p.Coprime r :=
      (Nat.coprime_primes hpp (hQ r hr).1).mpr (by rintro rfl; exact hp hr)
    have he : (∏ r ∈ P, (1 - 1/cost (d*p) r)) = ∏ r ∈ P, (1 - 1/cost d r) := by
      apply prod_congr rfl
      intro r hr
      have hn := (hQ r hr).1.coprime_iff_not_dvd.mp (hc r hr).symm
      simp only [cost,(hQ r hr).1.dvd_mul,hn,or_false]
    have h := (ih d hd hQ).sub (ih (d*p) (hd.mul (hpp.odd_of_ne_two hpg.ne')) hQ)
    rw [he,totient_step d p hpp] at h
    simp only [insertCount P p d _ hd hc,sub_mul,sub_div]
    rw [prod_insert hp]
    convert h using 2
    simp only [div_eq_mul_inv,mul_inv]
    ring

private theorem totient_normalize (d : ℕ) (hd : Odd d) :
    ((1/2) / ((d^2).totient:ℝ)) * (∏ p ∈ d.primeFactors, (((p:ℝ)-1)/p)) =
      (1/2) / (d:ℝ)^2 := by
  have he := Nat.totient_mul_prod_primeFactors (d^2)
  rw [Nat.primeFactors_pow d (by decide : 2 ≠ 0)] at he
  have h := congrArg (Nat.cast : ℕ → ℝ) he
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_prod,Nat.cast_prod] at h
  have hcast : (∏ p ∈ d.primeFactors, ((↑(p-1:ℕ)):ℝ)) =
      ∏ p ∈ d.primeFactors, ((p:ℝ)-1) := by
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.mem_primeFactors.mp hp).1.pos,Nat.cast_one]
  rw [hcast] at h
  have hp : 0 < (∏ p ∈ d.primeFactors, (p:ℝ)) :=
    prod_pos (fun p hp => by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd.pos
  have ht : 0 < ((d^2).totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hd.pos 2)
  rw [prod_div_distrib]
  field_simp
  linarith

private def basic (p : ℕ) : ℝ := 1 - 1/((p:ℝ)*(p-1))
private def extra (p : ℕ) : ℝ := ((p:ℝ)^2-1) / ((p:ℝ)^2-p-1)
private def normFactor (p : ℕ) : ℝ := ((p:ℝ)-1)/p

private theorem factor_split (d p : ℕ) (hp : 2 < p) :
    1 - 1 / cost d p =
      basic p * (if p ∣ d then extra p * normFactor p else 1) := by
  unfold cost
  split
  · have h : 2 < (p:ℝ) := by exact_mod_cast hp
    have hu : 0 < (p:ℝ) := by linarith
    have hv : 0 < (p:ℝ)-1 := by linarith
    have hw : 0 < (p:ℝ)^2-p-1 := by nlinarith
    have he : basic p = ((p:ℝ)^2-p-1) / (p*(p-1:ℝ)) := by
      unfold basic
      field_simp
    rw [he,← mul_assoc,extra,div_mul_div_comm,mul_comm ((p:ℝ)^2-p-1),
      mul_div_mul_right _ _ hw.ne']
    unfold normFactor
    field_simp
  · rw [mul_one]
    rfl

private theorem prime_filter (d Y : ℕ) (hd : Odd d) (hle : d ≤ Y) :
    (artinPrimes Y).filter (fun p => p ∣ d) = d.primeFactors := by
  ext p
  simp only [artinPrimes,mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
  constructor
  · exact fun h => ⟨h.1.1.2,h.2,hd.pos.ne'⟩
  · rintro ⟨hp,hpd,_⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      have h := Nat.odd_iff.mp hd
      omega
    exact ⟨⟨⟨(Nat.le_of_dvd hd.pos hpd).trans hle,hp⟩,
      lt_of_le_of_ne hp.two_le hp2.symm⟩,hpd⟩

private theorem factor_total (d Y : ℕ) (hd : Odd d) (hle : d ≤ Y) :
    ((1/2) / ((d^2).totient:ℝ)) * (∏ p ∈ artinPrimes Y, (1 - 1/cost d p)) =
      artinPartial Y * squareFactor d := by
  have he : (∏ p ∈ artinPrimes Y, (1 - 1/cost d p)) =
      ∏ p ∈ artinPrimes Y, basic p * (if p ∣ d then extra p * normFactor p else 1) :=
    prod_congr rfl (fun p hp => factor_split d p (mem_filter.mp hp).2)
  rw [he,prod_mul_distrib,← prod_filter,prime_filter d Y hd hle,prod_mul_distrib]
  have hn : ((1/2) / ((d^2).totient:ℝ)) * (∏ p ∈ d.primeFactors, normFactor p) =
      (1/2) / (d:ℝ)^2 := totient_normalize d hd
  rw [show artinPartial Y = 1/2 * ∏ p ∈ artinPrimes Y, basic p by rfl,
    show squareFactor d = (∏ p ∈ d.primeFactors, extra p) / (d:ℝ)^2 by rfl]
  calc
    _ = (((1/2) / ((d^2).totient:ℝ)) * ∏ p ∈ d.primeFactors, normFactor p) *
        ((∏ p ∈ artinPrimes Y, basic p) * ∏ p ∈ d.primeFactors, extra p) := by ring
    _ = _ := by rw [hn]; ring

end SquareFinite
open SquareFinite

theorem squareRoot_finite (d Y : ℕ) (hd : Odd d) (hle : d ≤ Y) :
    Tendsto (fun X : ℕ => ((squareRootSet d Y X).card:ℝ) * log X / X)
      atTop (𝓝 (artinPartial Y * squareFactor d)) := by
  rw [← factor_total d Y hd hle]
  exact finite (artinPrimes Y) d hd (fun p hp =>
    ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩)

theorem squareFactor_one : squareFactor 1 = 1 := by simp [squareFactor]

theorem squareFactor_three : squareFactor 3 = 8/45 := by
  rw [squareFactor,Nat.prime_three.primeFactors,prod_singleton]
  norm_num

end
end MooreDensity


