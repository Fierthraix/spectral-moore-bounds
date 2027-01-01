module

public import EvenLittle

/-!
# All even intermediate class sizes, including when four divides the degree
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open SharpMoore.General Finset Filter Asymptotics

theorem even_alternative {k a b : ℕ} (ha : 1 < a) (h : a < k) (he : Even a)
    (hk : Even k) (hb : b = k*(k-1)/a+1) (D : Tests k a b) :
    IsSquare k ∨ IsSquare (k-a) := by
  by_cases ho : Odd (b-1)
  · exact Or.inr (odd_quotient h ho D)
  left
  have hb' : 0 < b := hb.symm ▸ Nat.succ_pos _
  have hle : b ≤ k*(k-1)+a := by have := Nat.div_le_self (k*(k-1)) a; omega
  have hod : Odd (k*(k-1)+a-b) := by
    have h₁ := Nat.even_iff.mp (hk.mul_right (k-1))
    have h₂ := Nat.even_iff.mp he
    rw [Nat.odd_iff] at ho ⊢
    omega
  have hak : (a:ℚ) < k := by exact_mod_cast h
  have hkp : (0:ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨z,hz⟩ := D.quotient_rat
  have hn : z ≠ 0 := by
    have hpos : 0 < ((k:ℚ)-a)^(b-1) * (k:ℚ)^2 := by
      have := sub_pos.mpr hak
      positivity
    rw [hz] at hpos
    exact fun e => by simp [e] at hpos
  have hh := D.incidence_rat
  rw [hz,← sq z] at hh
  exact Rat.isSquare_natCast_iff.mp (strip_square hkp.ne' hn hod hh)

theorem square_excess {k a : ℕ} (ha : 1 < a) (hd : a ∣ k) (hlt : a < k)
    (hs : IsSquare (k-a)) :
    ∃ d r t : ℕ, 0 < d ∧ 0 < r ∧ 0 < t ∧ k = d*r^2*(1+d*t^2) := by
  obtain ⟨z,hz⟩ := hs
  obtain ⟨r,d,he,hf⟩ := exists_sq_mul_squarefree a
  have hdpos : 0 < d := by
    by_contra! h
    rw [show d=0 by omega,mul_zero] at he
    omega
  have hrpos : 0 < r := by
    by_contra! h
    rw [show r=0 by omega, zero_pow (by decide : 2 ≠ 0), zero_mul] at he
    omega
  have hdz : a ∣ z^2 := by
    rw [sq, ← hz]
    exact Nat.dvd_sub hd (dvd_refl _)
  obtain ⟨u,hu⟩ := hdz
  rw [← he, mul_assoc] at hu
  obtain ⟨w,hw⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show r^2 ∣ z^2 from ⟨d*u,hu⟩)
  rw [hw,mul_pow] at hu
  have hw' := Nat.mul_left_cancel (by positivity : 0 < r^2) hu
  obtain ⟨t,ht⟩ := (hf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (show d ∣ w^2 from ⟨u,hw'⟩)
  have htpos : 0 < t := by
    by_contra! h
    rw [hw,ht,show t=0 by omega,mul_zero,mul_zero,mul_zero] at hz
    omega
  refine ⟨d,r,t,hdpos,hrpos,htpos,?_⟩
  conv_lhs => rw [show k = a + z*z by omega,hw,ht,← he]
  ring

private theorem triple_info {d r t Y : ℕ} :
    (d,r,t) ∈ factorTriples Y ↔ 0 < d ∧ 0 < r ∧ 0 < t ∧ d*r*t ≤ Y := by
  simp only [factorTriples, mem_filter, mem_product, mem_Icc]
  constructor
  · exact fun ⟨⟨⟨hd,_⟩,⟨hr,_⟩,ht,_⟩,h⟩ => ⟨hd,hr,ht,h⟩
  · rintro ⟨hd,hr,ht,h⟩
    have hdr := (Nat.le_mul_of_pos_right _ ht).trans h
    exact ⟨⟨⟨hd,(Nat.le_mul_of_pos_right _ hr).trans hdr⟩,
      ⟨hr,(Nat.le_mul_of_pos_left _ hd).trans hdr⟩,
      ht,(Nat.le_mul_of_pos_left _ (Nat.mul_pos hd hr)).trans h⟩,h⟩


def tripleCount (X : ℕ) := factorTriples X.sqrt

/-- In the first image the degree is a square. In the second, its difference
from a proper divisor is a square. The parameter counted is half the degree. -/
def halfEvents (X : ℕ) : Finset ℕ :=
  ((tripleCount (2*X)).image fun z => z.1^2/2) ∪
  ((tripleCount (2*X)).image fun z => z.1*z.2.1^2*(1+z.1*z.2.2^2)/2)

theorem half_event {m X a : ℕ} (ha : 1<a) (hd : a ∣ 2*m) (hlt : a < 2*m)
    (hm : m ≤ X) (he : Even a) (D : Tests (2*m) a (2*m*(2*m-1)/a+1)) :
    m ∈ halfEvents X := by
  rw [halfEvents,mem_union,mem_image,mem_image]
  rcases even_alternative ha hlt he (even_two_mul _) rfl D with h|h
  · obtain ⟨r,hr⟩ := h
    have hr' : 0 < r := by
      by_contra! h
      rw [show r=0 by omega, zero_mul] at hr
      omega
    left
    refine ⟨(r,1,1),triple_info.mpr ⟨hr',by decide,by decide,Nat.le_sqrt.mpr ?_⟩,?_⟩
    · simp only [mul_one]
      omega
    · change r^2/2 = m
      rw [sq]
      omega
  · obtain ⟨d,r,t,h₁,h₂,h₃,h₄⟩ := square_excess ha hd hlt h
    right
    refine ⟨(d,r,t),triple_info.mpr ⟨h₁,h₂,h₃,Nat.le_sqrt.mpr ?_⟩,?_⟩
    · rw [show d*r^2*(1+d*t^2) = d*r^2+d*r*t*(d*r*t) by ring] at h₄
      omega
    · change d*r^2*(1+d*t^2)/2 = m
      omega

open Real

theorem triple_little :
    (fun X : ℕ => ((tripleCount X).card : ℝ)) =o[atTop]
    (fun X : ℕ => (X : ℝ)/Real.log X) := by
  let C := 2 / log 2
  have ha : (fun x : ℝ => C^2 * log x ^ 3) =o[atTop] (fun x : ℝ => √x) := by
    simpa only [rpow_natCast, ← sqrt_eq_rpow] using
      (isLittleO_log_rpow_rpow_atTop (↑(3 : ℕ)) (by norm_num : (0 : ℝ) < 1/2)).const_mul_left (C^2)
  refine isLittleO_iff.mpr (fun ε hε => ?_)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    (ha.comp_tendsto tendsto_natCast_atTop_atTop).bound hε] with X hX h
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hlog : 0 < log (X:ℝ) := hl.trans_le (log_le_log (by norm_num) hx)
  have hs : (↑X.sqrt : ℝ) ≤ √(X:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast Nat.sqrt_le X
  have hb : (↑(Nat.log 2 X.sqrt) : ℝ) + 1 ≤ C * log X := by
    have h₁ : (↑(Nat.log 2 X) : ℝ) ≤ log X / log 2 := by
      simpa only [logb, Nat.cast_ofNat] using natLog_le_logb X 2
    have h₂ : (1:ℝ) ≤ log X / log 2 := (one_le_div hl).mpr (log_le_log (by norm_num) hx)
    calc
      _ ≤ ↑(Nat.log 2 X) + (1:ℝ) := by
        gcongr
        exact Nat.sqrt_le_self _
      _ ≤ log X / log 2 + log X / log 2 := add_le_add h₁ h₂
      _ = C * log X := by unfold C; ring
  change ‖C^2 * log X ^ 3‖ ≤ ε * ‖√(X:ℝ)‖ at h
  rw [norm_of_nonneg (by positivity),norm_of_nonneg (by positivity)] at h
  rw [norm_of_nonneg (by positivity),norm_of_nonneg (by positivity)]
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hlog).mpr
  have hcard : ((tripleCount X).card : ℝ) ≤ ↑X.sqrt * (↑(Nat.log 2 X.sqrt) + (1:ℝ))^2 := by
    exact_mod_cast card_factorTriples X.sqrt
  calc
    _ ≤ (↑X.sqrt * (↑(Nat.log 2 X.sqrt) + (1:ℝ))^2) * log X :=
      mul_le_mul_of_nonneg_right hcard hlog.le
    _ ≤ (√(X:ℝ) * (C * log X)^2) * log X := by gcongr
    _ = √(X:ℝ) * (C^2 * log X ^ 3) := by ring
    _ ≤ √(X:ℝ) * (ε * √(X:ℝ)) := by gcongr
    _ = ε * (X:ℝ) := by rw [mul_left_comm, ← sq, sq_sqrt (by positivity)]


theorem half_little :
    (fun X : ℕ => ((halfEvents X).card : ℝ)) =o[atTop]
      (fun X : ℕ => (X:ℝ)/Real.log X) := by
  have ht : Tendsto (fun X : ℕ => 2*X) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun x => by change x ≤ 2*x; omega) tendsto_id
  have hc := (triple_little.comp_tendsto ht).const_mul_left 2
  apply IsBigO.trans_isLittleO _ (hc.trans_isBigO ?_)
  · apply isBigO_of_le
    intro X
    simp only [Function.comp_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    unfold halfEvents
    rw [two_mul (α:=ℝ)]
    norm_cast
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  · refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop (2:ℕ)] with X hX
    have hx : (1:ℝ) < X := by exact_mod_cast hX
    have hd : (X:ℝ) ≤ 2*X := by linarith
    simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat,Real.norm_eq_abs]
    rw [abs_of_nonneg (by have := log_pos (hx.trans_le hd); positivity),
      abs_of_nonneg (by have := log_pos hx; positivity),← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (log_pos hx)
      (log_le_log (by positivity) hd)

end
end MooreDensity

