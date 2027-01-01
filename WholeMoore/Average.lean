module

public import Mertens
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Averaging the factor from the fixed coordinate

For any 0 < z ≤ 1 the local weight is z + O(1/p) at exact prime
divisors and bounded on all powers. We sum the logarithmically weighted
function using the von Mangoldt identity and Chebyshev's upper bound.
The remaining harmonic sum is controlled by a finite Euler product.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox

open Finset ArithmeticFunction

/-- Weight of the omitted primes, including the prefilter at exact divisors. -/
def averageWeight (C z : ℝ) (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, (1+C/(p:ℝ))*(if p^2 ∣ m then 1 else z+C/(p:ℝ))

namespace Average

private def loc (C z : ℝ) (m p : ℕ) : ℝ :=
  (1+C/(p:ℝ))*(if p^2 ∣ m then 1 else z+C/(p:ℝ))

variable {C z : ℝ} (hC : 0 ≤ C) (hz : 0 < z) (hz' : z ≤ 1)

include hC hz in
private theorem loc_nonneg (m p : ℕ) : 0 ≤ loc C z m p := by
  unfold loc
  split <;> positivity

include hC hz in
theorem nonneg (m : ℕ) : 0 ≤ averageWeight C z m :=
  prod_nonneg fun p _ => loc_nonneg hC hz m p

private theorem mult {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a.Coprime b) :
    averageWeight C z (a*b) = averageWeight C z a * averageWeight C z b := by
  unfold averageWeight
  rw [Nat.primeFactors_mul ha hb,prod_union hab.disjoint_primeFactors]
  congr 1
  · apply prod_congr rfl
    intro p hp
    have hc := (Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors hp) hab).pow_left 2
    simp only [hc.dvd_mul_right]
  · apply prod_congr rfl
    intro p hp
    have hc := (Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors hp) hab.symm).pow_left 2
    simp only [hc.dvd_mul_left]

private def harm (C z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun m => averageWeight C z m / m, by simp⟩

private theorem harm_mult : (harm C z).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨?_,?_⟩
  · change averageWeight C z 1 / (1:ℕ) = 1
    simp [averageWeight]
  · intro a b ha hb hab
    change averageWeight C z (a*b) / ((a*b:ℕ):ℝ) =
      averageWeight C z a / a * (averageWeight C z b / b)
    rw [mult ha hb hab,Nat.cast_mul,div_mul_div_comm]

private theorem euler_eq {n : ℕ} (hn : n ≠ 0) :
    (∑ m ∈ n.divisors, averageWeight C z m / m) =
      ∏ p ∈ n.primeFactors, ∑ j ∈ range (n.factorization p+1),
        averageWeight C z (p^j) / (p:ℝ)^j := by
  change (∑ m ∈ n.divisors, harm C z m) = _
  rw [← coe_mul_zeta_apply,
    (harm_mult.mul isMultiplicative_zeta.natCast).multiplicative_factorization _ hn,
    Finsupp.prod,Nat.support_factorization]
  apply prod_congr rfl
  intro p hp
  rw [coe_mul_zeta_apply,Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  apply sum_congr rfl
  intro j _
  rw [← Nat.cast_pow]
  rfl

include hC hz hz' in
private theorem loc_bounds (m : ℕ) {p : ℕ} (hp : p.Prime) :
    z ≤ loc C z m p ∧ loc C z m p ≤ (1+C)^2 := by
  have hl : 0 ≤ C/(p:ℝ) := by positivity
  have hu : C/(p:ℝ) ≤ C := div_le_self hC (by exact_mod_cast hp.pos)
  have hh : z ≤ (if p^2 ∣ m then (1:ℝ) else z+C/(p:ℝ)) ∧
      (if p^2 ∣ m then (1:ℝ) else z+C/(p:ℝ)) ≤ 1+C := by
    split <;> constructor <;> linarith
  unfold loc
  rw [sq (1+C)]
  exact ⟨(one_mul z).symm.le.trans (mul_le_mul (by linarith) hh.1 hz.le (by positivity)),
    mul_le_mul (by linarith) hh.2 (hz.le.trans hh.1) (by positivity)⟩

private theorem power_eq {p j : ℕ} (hp : p.Prime) (hj : j ≠ 0) :
    averageWeight C z (p^j) = loc C z (p^j) p := by
  rw [averageWeight,Nat.primeFactors_prime_pow hj hp,prod_singleton]
  rfl

include hC hz' in
private theorem prime_bound {p : ℕ} (hp : p.Prime) :
    averageWeight C z p ≤ z + (1+C)^2/(p:ℝ) := by
  have h : ¬p^2 ∣ p := fun hd => by
    have h₀ := Nat.le_of_dvd hp.pos hd
    have h₁ := hp.two_le
    nlinarith
  rw [averageWeight,hp.primeFactors,prod_singleton,ite_eq_right h]
  have h₁ : 1 ≤ (p:ℝ) := by exact_mod_cast hp.pos
  have h₂ : 0 < (p:ℝ) := by linarith
  field_simp
  nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.mpr h₁),
    mul_nonneg (mul_nonneg hC h₂.le) (sub_nonneg.mpr hz')]

include hC hz hz' in
private theorem step {d q : ℕ} (hd : d ≠ 0) (hq : IsPrimePow q) :
    averageWeight C z (d*q) ≤ (1+C)^2/z * averageWeight C z d := by
  obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let S := d.primeFactors.erase p
  let R := ∏ r ∈ S, loc C z d r
  have hR : 0 ≤ R := prod_nonneg fun _ _ => loc_nonneg hC hz _ _
  have hedge : (d*p^j).primeFactors = insert p S := by
    rw [Nat.primeFactors_mul hd (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_prime_pow hj.ne' hp]
    simp [S]
  have he : averageWeight C z (d*p^j) = loc C z (d*p^j) p * R := by
    change (∏ r ∈ (d*p^j).primeFactors, loc C z (d*p^j) r) = _
    rw [hedge,prod_insert (notMem_erase _ _)]
    congr 1
    apply prod_congr rfl
    intro r hr
    obtain ⟨hn,hr'⟩ := mem_erase.mp hr
    have hc := ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hr') hp).mpr hn).pow 2 j
    simp only [loc,hc.dvd_mul_right]
  have hlo : z*R ≤ averageWeight C z d := by
    by_cases h : p ∈ d.primeFactors
    · exact (mul_le_mul_of_nonneg_right (loc_bounds hC hz hz' d hp).1 hR).trans
        (mul_prod_erase d.primeFactors (loc C z d) h).le
    · have he' : R = averageWeight C z d := by unfold R S; rw [erase_eq_of_notMem h]; rfl
      exact (mul_le_of_le_one_left hR hz').trans he'.le
  rw [he,div_mul_eq_mul_div]
  apply le_trans (mul_le_mul_of_nonneg_right (loc_bounds hC hz hz' _ hp).2 hR)
  rw [le_div_iff₀ hz,mul_assoc,mul_comm R z]
  exact mul_le_mul_of_nonneg_left hlo (by positivity)

include hC hz hz' in
private theorem high_powers {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (∑ j ∈ range n, averageWeight C z (p^(j+2)) / (p:ℝ)^(j+2)) ≤
      ((1+C)^2/(p:ℝ)^2) * 2 := by
  have hp' : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hh : 1/(p:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp'
  calc
    _ ≤ ∑ j ∈ range n, ((1+C)^2/(p:ℝ)^2) * (1/2:ℝ)^j := by
      apply sum_le_sum
      intro j _
      rw [pow_add (p:ℝ),mul_comm ((p:ℝ)^j),div_mul_eq_div_div,div_eq_mul_one_div _ ((p:ℝ)^j),
        ← one_div_pow]
      apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hh _) (by positivity) (by positivity)
      rw [power_eq hp (by omega : j+2 ≠ 0)]
      exact div_le_div_of_nonneg_right (loc_bounds hC hz hz' _ hp).2 (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := n)
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      norm_num at h ⊢
      exact h

private def error (C : ℝ) (p : ℕ) := 3*(1+C)^2 * (1/(p:ℝ)^2)

include hC hz hz' in
private theorem local_sum {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (∑ j ∈ range (n+1), averageWeight C z (p^j) / (p:ℝ)^j) ≤
      1 + z/(p:ℝ) + error C p := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ (n+1)))
    (fun j _ _ => div_nonneg (nonneg hC hz _) (by positivity)))
  rw [sum_range_succ',sum_range_succ']
  simp only [zero_add, pow_zero, pow_one, div_one,show averageWeight C z 1 = 1 by
    simp [averageWeight]]
  have h₁ := high_powers hC hz hz' hp n
  have h₂ := div_le_div_of_nonneg_right (prime_bound hC hz' hp) hp'.le
  refine (add_le_add_left (add_le_add h₁ h₂) 1).trans ?_
  unfold error
  exact le_of_eq (by ring)

private def correction (C : ℝ) :=
  Real.exp (3*(1+C)^2 * ∑' n : ℕ, 1/(n:ℝ)^2)

private theorem error_product (C : ℝ) (P : Finset ℕ) :
    (∏ p ∈ P, Real.exp (error C p)) ≤ correction C := by
  unfold correction error
  rw [← Real.exp_sum,← mul_sum]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum P
    (fun _ _ => by positivity)

include hz in
private theorem local_exp (C : ℝ) {p : ℕ} (hp : p.Prime) :
    1 + z/(p:ℝ) + error C p ≤
      (1-1/(p:ℝ))^(-z) * Real.exp (error C p) := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hpos : 0 < 1-1/(p:ℝ) :=
    sub_pos.mpr ((div_lt_one (by linarith : 0 < (p:ℝ))).mpr hp')
  rw [Real.rpow_def_of_pos hpos,← Real.exp_add]
  have hl := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hpos) hz.le
  apply le_trans _ (Real.add_one_le_exp _)
  rw [div_eq_mul_one_div z]
  linarith

include hz in
private theorem main_product {P : Finset ℕ} {X : ℕ} (hX : 2 ≤ X)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ X) :
    (∏ p ∈ P, (1-1/(p:ℝ))^(-z)) ≤ (24 * Real.log X)^z := by
  have hpos : 0 < 24*Real.log X :=
    mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (show 1 < X by omega)))
  have hm := mertens_lower P (X:ℝ) (by exact_mod_cast hX)
    (fun p h => ⟨(hP p h).1,by exact_mod_cast (hP p h).2⟩)
  have hl (p : ℕ) (h : p ∈ P) : 0 ≤ 1-1/(p:ℝ) := by
    have hp : 1 < (p:ℝ) := by exact_mod_cast (hP p h).1.one_lt
    exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p:ℝ))).mpr hp.le)
  rw [Real.finsetProd_rpow P _ hl]
  apply le_trans (Real.rpow_le_rpow_of_nonpos (by positivity) hm (neg_nonpos.mpr hz.le))
  rw [one_div, Real.inv_rpow hpos.le, Real.rpow_neg hpos.le, inv_inv]

include hC hz hz' in
private theorem harmonic_bound (X : ℕ) (hX : 2 ≤ X) :
    (∑ m ∈ Icc 1 X, averageWeight C z m / m) ≤
      (24 * Real.log X)^z * correction C := by
  let P := X.factorial.primeFactors
  have hP (p) (h : p ∈ P) : p.Prime ∧ p ≤ X := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
    exact ⟨hp,(Nat.Prime.dvd_factorial hp).mp hd⟩
  have hs : Icc 1 X ⊆ X.factorial.divisors := by
    intro m hm
    obtain ⟨hm,hx⟩ := mem_Icc.mp hm
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial hm hx,Nat.factorial_ne_zero _⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => div_nonneg (nonneg hC hz _) (by positivity)))
  rw [euler_eq (Nat.factorial_ne_zero X)]
  refine le_trans ?_ (mul_le_mul (main_product hz hX hP) (error_product C P)
    (prod_nonneg fun _ _ => (Real.exp_pos _).le) ?_)
  · rw [← prod_mul_distrib]
    apply prod_le_prod₀
    · exact fun _ _ => sum_nonneg fun _ _ => div_nonneg (nonneg hC hz _) (by positivity)
    · intro p hp
      exact (local_sum hC hz hz' (hP p hp).1 _).trans (local_exp hz C (hP p hp).1)
  · have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega) : 1 ≤ (X:ℝ))
    positivity

private abbrev Terms := Σ _ : ℕ, ℕ × ℕ

private def terms (X : ℕ) : Finset Terms := (Icc 1 X).sigma (fun m => m.divisorsAntidiagonal)

private def proj (t : Terms) : Σ _ : ℕ, ℕ := ⟨t.2.1,t.2.2⟩

private theorem proj_inj (X : ℕ) : Set.InjOn proj ↑(terms X) := by
  rintro ⟨m,d,q⟩ ht ⟨n,e,r⟩ hu h
  have he := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp ht).2).1
  have hf := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hu).2).1
  simp only [proj,Sigma.mk.inj_iff,heq_eq_eq] at h
  obtain ⟨rfl,rfl⟩ := h
  dsimp at he hf
  rw [← he,← hf]

private theorem proj_range (X : ℕ) :
    (terms X).image proj ⊆ (Icc 1 X).sigma (fun d => Icc 0 (X/d)) := by
  intro t ht
  obtain ⟨⟨m,d,q⟩,hs,rfl⟩ := mem_image.mp ht
  obtain ⟨hm,h⟩ := mem_sigma.mp hs
  obtain ⟨he,h0⟩ := Nat.mem_divisorsAntidiagonal.mp h
  dsimp at he
  obtain ⟨_,hle⟩ := mem_Icc.mp hm
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => h0 (by rw [← he,h,zero_mul])
  exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd,(Nat.le_of_dvd (Nat.pos_of_ne_zero h0)
    (show d ∣ m by rw [← he]; exact dvd_mul_right _ _)).trans hle⟩,
    mem_Icc.mpr ⟨Nat.zero_le q,(Nat.le_div_iff_mul_le hd).mpr (by change q*d ≤ X; rw [mul_comm,he]; exact hle)⟩⟩

include hC hz hz' in
private theorem log_reduce (X : ℕ) :
    (∑ m ∈ Icc 1 X, averageWeight C z m * Real.log m) ≤
      ∑ d ∈ Icc 1 X, ∑ q ∈ Icc 0 (X/d), ((1+C)^2/z * averageWeight C z d) * Λ q := by
  have he (m : ℕ) : averageWeight C z m * Real.log m =
      ∑ t ∈ m.divisorsAntidiagonal, averageWeight C z m * Λ t.2 := by
    rw [Nat.sum_divisorsAntidiagonal' (fun _ q => averageWeight C z m * Λ q),
      ← mul_sum,vonMangoldt_sum]
  simp_rw [he]
  rw [sum_sigma',sum_sigma']
  refine sum_le_sum_of_injOn proj (proj_inj X) (proj_range X) ?_ ?_
  · rintro ⟨m,d,q⟩ ht
    obtain ⟨he,h0⟩ := Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp ht).2
    dsimp at he
    have hd : d ≠ 0 := fun h => h0 (by rw [← he,h,zero_mul])
    change averageWeight C z m * Λ q ≤ ((1+C)^2/z * averageWeight C z d) * Λ q
    by_cases hq : Λ q = 0
    · simp [hq]
    rw [← he]
    exact mul_le_mul_of_nonneg_right (step hC hz hz' hd (vonMangoldt_ne_zero_iff.mp hq))
      vonMangoldt_nonneg
  · exact fun _ _ _ => mul_nonneg (mul_nonneg (by positivity) (nonneg hC hz _)) vonMangoldt_nonneg

private def K (C z : ℝ) : ℝ := (1+C)^2/z * (Real.log 4+4)

include hz in
private theorem K_nn (C : ℝ) : 0 ≤ K C z :=
  mul_nonneg (by positivity) (add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))

include hC hz hz' in
private theorem log_bound (X : ℕ) (hX : 2 ≤ X) :
    (∑ m ∈ Icc 1 X, averageWeight C z m * Real.log m) ≤
      K C z * X * ((24*Real.log X)^z * correction C) := by
  apply le_trans (log_reduce hC hz hz' X)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_bound hC hz hz' X hX)
    (mul_nonneg (K_nn hz C) (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro d _
  have h := Chebyshev.psi_le_const_mul_self (show 0 ≤ ((X/d:ℕ):ℝ) by positivity)
  rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left Nat.cast_div_le
    (add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)))
  rw [← mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left h' (mul_nonneg (by positivity) (nonneg hC hz _)))
  unfold K
  exact le_of_eq (by ring)

private theorem lower_log {m i : ℕ} (hi : 0 < i) (hm : 2^i ≤ m) :
    1 + (i:ℝ) ≤ 4 * Real.log m := by
  have hm' : (2:ℝ)^i ≤ m := by exact_mod_cast hm
  have h := Real.log_le_log (by positivity) hm'
  rw [Real.log_pow] at h
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by
    have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hl
    linarith
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  nlinarith

private theorem upper_log (i : ℕ) :
    Real.log ((2^(i+1):ℕ):ℝ) ≤ 1+(i:ℝ) := by
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_add,Nat.cast_one,add_comm]
  apply mul_le_of_le_one_right (by positivity)
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

include hC hz hz' in
private theorem dyadic (i : ℕ) (hi : 0 < i) :
    (∑ m ∈ Ico (2^i) (2^(i+1)), averageWeight C z m) * (1+(i:ℝ)) ≤
      8*K C z*(24:ℝ)^z*correction C * (2:ℝ)^i * (1+(i:ℝ))^z := by
  let X := 2^(i+1)
  have hX : 2 ≤ X := Nat.le_self_pow (Nat.succ_ne_zero i) 2
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hK := K_nn hz C
  have hcorr : 0 ≤ correction C := (Real.exp_pos _).le
  calc
    _ ≤ 4 * ∑ m ∈ Ico (2^i) X, averageWeight C z m * Real.log m := by
      rw [sum_mul,mul_sum]
      apply sum_le_sum
      intro m hm
      rw [mul_left_comm 4]
      exact mul_le_mul_of_nonneg_left (lower_log hi (mem_Ico.mp hm).1) (nonneg hC hz _)
    _ ≤ 4 * ∑ m ∈ Icc 1 X, averageWeight C z m * Real.log m := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum_of_subset_of_nonneg
      · intro m hm
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hm
        exact mem_Icc.mpr ⟨(Nat.one_le_pow i 2 (by decide)).trans h₁,h₂.le⟩
      · intro m hm _
        exact mul_nonneg (nonneg hC hz _) (Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hm).1))
    _ ≤ 4 * (K C z * X * ((24*Real.log X)^z * correction C)) :=
      mul_le_mul_of_nonneg_left (log_bound hC hz hz' X hX) (by norm_num)
    _ ≤ 4 * (K C z * X * ((24*(1+(i:ℝ)))^z * correction C)) := by
      gcongr
      exact upper_log i
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      unfold X
      rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ]
      ring

end Average

open Average in
/-- Uniform dyadic average at any fixed 0 < z ≤ 1. -/
theorem average (C z : ℝ) (hC : 0 ≤ C) (hz : 0 < z) (hz' : z ≤ 1) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ i : ℕ,
      (∑ m ∈ Ico (2^i) (2^(i+1)), averageWeight C z m) ≤
        C'*(2:ℝ)^i/(1+(i:ℝ))^(1-z) := by
  let B := 8*K C z*(24:ℝ)^z*correction C
  have hB : 0 ≤ B := by
    have h := K_nn hz C
    unfold B correction
    positivity
  refine ⟨B+1,by positivity,fun i => ?_⟩
  by_cases hi : i = 0
  · subst i
    simpa [Nat.Ico_succ_singleton,averageWeight] using (show 1 ≤ B+1 by linarith)
  · rw [Real.rpow_sub (by positivity),Real.rpow_one,div_div_eq_mul_div,le_div_iff₀ (by positivity)]
    exact (dyadic hC hz hz' i (Nat.pos_of_ne_zero hi)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show B ≤ B+1 by linarith) (by positivity)) (by positivity))

end MooreDensity.DetBox
end
