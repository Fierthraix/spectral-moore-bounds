module

public import Mertens
public import Scales

/-!
# Explicit dyadic bounds for the two sieve weights

From index 40000 onward, the logarithm of the small-prime cutoff lies
between i/8000 and i. A polynomial estimate absorbs the two remainder
terms, with no comparability hypothesis on the lengths besides i ≤ j.
-/

@[expose] public section
namespace MooreDensity
open Finset Real
noncomputable section

private theorem mem_small (i p : ℕ) :
    p ∈ smallP i ↔ p ≤ threshold i ∧ p.Prime ∧ 5 ≤ p := by
  simp only [smallP,mem_filter,mem_range,Nat.lt_succ_iff]

private theorem thresh_two (i : ℕ) (hi : 40000 ≤ i) : 2 ≤ (threshold i : ℝ) := by
  have h : 2^1 ≤ (2:ℕ)^(i/2000) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_one] at h
  exact_mod_cast h

private theorem log_threshold (i : ℕ) (hi : 40000 ≤ i) :
    (i:ℝ)/8000 ≤ log (threshold i) ∧ log (threshold i) ≤ i := by
  have hlo : 1/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have hhi : log 2 ≤ 1 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ : (i:ℝ) ≤ 4000 * (↑(i/2000:ℕ):ℝ) :=
    by exact_mod_cast (show i ≤ 4000 * (i/2000) by omega)
  have h₂ : (↑(i/2000:ℕ):ℝ) ≤ i := by exact_mod_cast Nat.div_le_self i 2000
  rw [threshold, Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℝ) (i/2000))]
  · linarith [mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α:=ℝ) (i/2000))]

private theorem product_cutoff (i : ℕ) (hi : 40000 ≤ i) :
    1/(24*(i:ℝ)) ≤ (∏ p ∈ smallP i, (1-1/(p:ℝ))) ∧
      (∏ p ∈ smallP i, (1-1/(p:ℝ))) ≤ 24000/(i:ℝ) := by
  have ht := thresh_two i hi
  have hpos : 0 < log (threshold i) := log_pos (by linarith)
  have hip : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  obtain ⟨hl,hu⟩ := log_threshold i hi
  constructor
  · apply le_trans _ (mertens_lower (smallP i) (threshold i) ht ?_)
    · exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · intro p hp
      obtain ⟨ha,hb,_⟩ := (mem_small i p).mp hp
      exact ⟨hb,by exact_mod_cast ha⟩
  · apply le_trans (mertens_upper (smallP i) (threshold i) (by linarith)
      (fun p hp => ((mem_small i p).mp hp).2)
      (fun p hq hp hl => (mem_small i p).mpr ⟨by exact_mod_cast hl,hq,hp⟩))
    field_simp
    linarith

private theorem product_large (i j : ℕ) (hi : 40000 ≤ i) (hij : i ≤ j) :
    (∏ p ∈ largeP i j, (1-1/(p:ℝ))) ≤ 576000 * (i:ℝ) / j := by
  have hus : smallP i ⊆ smallP j := by
    intro p hp
    obtain ⟨ha,hb⟩ := (mem_small i p).mp hp
    exact (mem_small j p).mpr ⟨ha.trans (Nat.pow_le_pow_right (by decide)
      (show i/2000 ≤ j/2000 by omega)),hb⟩
  have hpos : 0 ≤ ∏ p ∈ largeP i j, (1-1/(p:ℝ)) := by
    apply prod_nonneg
    intro p hp
    have h : 5 ≤ (p:ℝ) := by exact_mod_cast ((mem_small j p).mp (mem_sdiff.mp hp).1).2.2
    have h' : 0 < (p:ℝ) := by linarith
    field_simp
    linarith
  have he := mul_le_mul_of_nonneg_left (product_cutoff i hi).1 hpos
  unfold largeP at he ⊢
  rw [prod_sdiff hus] at he
  have hgi := he.trans (product_cutoff j (hi.trans hij)).2
  have hip : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hjp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  field_simp at hgi ⊢
  linarith

private theorem scaled_inverse (P : Finset ℕ) (g : ℕ → ℝ) (i : ℕ)
    (hi : 40000 ≤ i) (hp : P ⊆ smallP i)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1 ∧ g p ≤ 3/(p:ℝ)) :
    0 ≤ 1 / weightMass P g (level i) ∧
      1 / weightMass P g (level i) ≤ 2 * ∏ p ∈ P, (1 - g p) := by
  have ht := thresh_two i hi
  have hprime (p) (h : p ∈ P) := ((mem_small i p).mp (hp h)).2.1
  have log_le : (∑ p ∈ P, g p * log p) ≤ 3 * (∑ p ∈ P, log p / p) := by
    rw [mul_sum]
    refine sum_le_sum (fun p h => ?_)
    apply le_trans (mul_le_mul_of_nonneg_right (hg p h).2.2
      (log_nonneg (by exact_mod_cast (hprime p h).pos)))
    exact le_of_eq (by ring)
  have hlog := prime_log_sum P (threshold i) (by linarith)
    (fun p h => ⟨hprime p h,by exact_mod_cast ((mem_small i p).mp (hp h)).1⟩)
  have hle : 12 * log (threshold i) ≤ log (level i) := by
    rw [threshold,level,Nat.cast_pow,Nat.cast_pow, Real.log_pow,Real.log_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 12 * (i/2000) ≤ i/100 by omega))
      (log_nonneg (by norm_num))
  constructor
  · apply div_nonneg (by norm_num)
    unfold weightMass score
    apply sum_nonneg
    intro s hs
    apply prod_nonneg
    intro p hh
    have h := hg p (mem_powerset.mp (mem_filter.mp hs).1 hh)
    exact div_nonneg h.1 (sub_nonneg.mpr h.2.1.le)
  · exact inverse_mass hprime (fun p h => (hg p h).1) (fun p h => (hg p h).2.1)
      (one_lt_pow₀ (by decide : (1:ℕ)<2) (by omega : i/100 ≠ 0)) (by linarith)

private def smallConstant : ℝ := 2048 * (24000:ℝ)^(5/2:ℝ)

private theorem small_bound (i : ℕ) (hi : 40000 ≤ i) :
    let H := weightMass (smallP i) oddDensity (level i)
    0 ≤ 1/H ∧ (1/H) * (i:ℝ)^(5/2:ℝ) ≤ smallConstant := by
  have hps (p : ℕ) (h : p ∈ smallP i) := ((mem_small i p).mp h).2.2
  have hne (p) (h : p ∈ smallP i) := oddDensity_bounds p (hps p h)
  obtain ⟨hpos,hbound⟩ := scaled_inverse (smallP i) oddDensity i hi (Finset.Subset.refl _)
    (fun p h => ⟨(hne p h).1.le, (hne p h).2.1.trans_lt (by norm_num), (hne p h).2.2⟩)
  have hprod : 0 ≤ ∏ p ∈ smallP i, (1-1/(p:ℝ)) := by
    apply le_trans _ (product_cutoff i hi).1
    positivity
  have h₁ := oddDensity_prod (smallP i) hps
  have h₂ := Real.rpow_le_rpow hprod (product_cutoff i hi).2 (by norm_num : (0:ℝ) ≤ 5/2)
  rw [Real.div_rpow (by norm_num) (by positivity)] at h₂
  have hip : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  refine ⟨hpos, ?_⟩
  apply (le_div_iff₀ (by positivity : 0 < (i:ℝ)^(5/2:ℝ))).mp
  unfold smallConstant
  rw [mul_div_assoc]
  linarith

private theorem large_bound (i j : ℕ) (hi : 40000 ≤ i) (hij : i ≤ j) :
    let J := weightMass (largeP i j) (fun p => 1/(p:ℝ)) (level j)
    0 ≤ 1/J ∧ (1/J) * (j:ℝ) ≤ 1152000 * i := by
  have hs : largeP i j ⊆ smallP j := fun _ hp => (mem_sdiff.mp hp).1
  have h (p) (hp : p ∈ largeP i j) :
      0 ≤ 1/(p:ℝ) ∧ 1/(p:ℝ)<1 ∧ 1/(p:ℝ) ≤ 3/(p:ℝ) := by
    have hpr : 5 ≤ (p:ℝ) := by exact_mod_cast ((mem_small j p).mp (hs hp)).2.2
    have pp : 0 < (p:ℝ) := by linarith
    refine ⟨by positivity, ?_, ?_⟩ <;> field_simp <;> linarith
  obtain ⟨hpos,hbound⟩ := scaled_inverse (largeP i j) (fun p => 1/(p:ℝ))
    j (hi.trans hij) hs h
  have hjp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  refine ⟨hpos, ?_⟩
  have hl := product_large i j hi hij
  apply (le_div_iff₀ hjp).mp
  rw [mul_div_assoc] at hl ⊢
  linarith

private theorem sixth_pow (n : ℕ) (hn : 64 ≤ n) : (n:ℝ)^6 ≤ 2^n := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 64 ≤ (n:ℝ) := by exact_mod_cast hn
    have h0 : 0 ≤ (n:ℝ)^6 := by positivity
    rw [Nat.cast_add,Nat.cast_one, pow_succ (2:ℝ)]
    calc
      _ ≤ ((11/10:ℝ) * n)^6 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by rw [mul_pow]; linarith

private theorem level_error (i j : ℕ) (hi : 40000 ≤ i) (hij : i ≤ j) :
    (level i : ℝ)^6 * (level j : ℝ)^4 * (j:ℝ)^(5/2:ℝ) ≤ (2:ℝ)^j := by
  have h1 : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
  have hr : (j:ℝ)^(5/2:ℝ) ≤ (j:ℝ)^3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  apply le_trans (mul_le_mul_of_nonneg_left hr (by positivity :
    0 ≤ (level i : ℝ)^6 * (level j : ℝ)^4))
  have hs := sixth_pow j (by omega)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← pow_mul (j:ℝ) 3 2]
  apply le_trans (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [level,level,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    ← pow_mul,← pow_mul,← pow_add,← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem short_error (i : ℕ) (hi : 40000 ≤ i) :
    (level i : ℝ)^6 * (i:ℝ)^(5/2:ℝ) ≤ (2:ℝ)^i := by
  have hh : 1 ≤ (level i : ℝ)^4 := by
    rw [level,Nat.cast_pow,Nat.cast_ofNat]
    exact one_le_pow₀ (one_le_pow₀ (by norm_num))
  exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hh)
    (by positivity)) (level_error i i hi le_rfl)

theorem numerics : ∃ C : ℝ, 0 < C ∧ ∃ I : ℕ, 40000 ≤ I ∧
    ∀ i j : ℕ, I ≤ i → i ≤ j →
      let U : ℕ := 2^(i+1)
      let V : ℕ := 2^(j+1)
      let D := level i
      let E := level j
      let H := weightMass (smallP i) oddDensity D
      let J := weightMass (largeP i j) (fun p => 1/(p:ℝ)) E
      ((U:ℝ)*V/H/J + 2*(D:ℝ)^6*V/J + 2*(U:ℝ)*D^6*E^4) ≤
        C * (2:ℝ)^(i+j) / ((i:ℝ)^(3/2:ℝ)*j) := by
  refine ⟨4*1152000*smallConstant + 4*1152000 + 4, by unfold smallConstant; positivity,
    40000, le_rfl, ?_⟩
  intro i j hi hij
  let H := weightMass (smallP i) oddDensity (level i)
  let J := weightMass (largeP i j) (fun p => 1/(p:ℝ)) (level j)
  have hp : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hq : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have h1 : 0 ≤ 1/H ∧ (1/H) * (i:ℝ)^(5/2:ℝ) ≤ smallConstant := small_bound i hi
  have h2 : 0 ≤ 1/J ∧ (1/J) * (j:ℝ) ≤ 1152000 * i := large_bound i j hi hij
  have hx : (i:ℝ)^(5/2:ℝ) = (i:ℝ)^(3/2:ℝ) * i := by
    rw [show (5/2:ℝ) = 3/2 + 1 by norm_num, Real.rpow_add_one hp.ne']
  have hy : (j:ℝ)^(5/2:ℝ) = (j:ℝ)^(3/2:ℝ) * j := by
    rw [show (5/2:ℝ) = 3/2 + 1 by norm_num, Real.rpow_add_one hq.ne']
  have main : (1/H)*(1/J)*(i:ℝ)^(3/2:ℝ)*j ≤ 1152000 * smallConstant := by
    have ha := mul_le_mul_of_nonneg_left h2.2 (mul_nonneg h1.1
      (by positivity : 0 ≤ (i:ℝ)^(3/2:ℝ)))
    rw [hx] at h1
    linarith
  have short : (level i : ℝ)^6 * (1/J) * (i:ℝ)^(3/2:ℝ)*j ≤ 1152000 * (2:ℝ)^i := by
    have ha := mul_le_mul_of_nonneg_left h2.2
      (by positivity : 0 ≤ (level i : ℝ)^6 * (i:ℝ)^(3/2:ℝ))
    have hb := short_error i hi
    rw [hx] at hb
    linarith
  have long : (level i : ℝ)^6 * (level j : ℝ)^4 * (i:ℝ)^(3/2:ℝ)*j ≤ (2:ℝ)^j := by
    have ha := Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) i)
      (by exact_mod_cast hij : (i:ℝ) ≤ (j:ℝ)) (by norm_num : (0:ℝ) ≤ 3/2)
    have hb := level_error i j hi hij
    rw [hy,← mul_assoc] at hb
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity)) hb
  have hma := mul_le_mul_of_nonneg_left main (by positivity : 0 ≤ (2:ℝ)^i * 2^j)
  have hsh := mul_le_mul_of_nonneg_left short (by positivity : 0 ≤ (2:ℝ)^j)
  have hlo := mul_le_mul_of_nonneg_left long (by positivity : 0 ≤ (2:ℝ)^i)
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_succ (2:ℝ) i, pow_succ (2:ℝ) j, pow_add (2:ℝ) i j]
  apply (le_div_iff₀ (by positivity)).mpr
  change ((2^i*2) * (2^j*2) / H / J + 2 * (level i:ℝ)^6 * (2^j*2) / J +
    2 * (2^i*2) * (level i:ℝ)^6 * (level j:ℝ)^4) * ((i:ℝ)^(3/2:ℝ)*j) ≤ _
  simp only [div_eq_mul_inv,one_mul] at hma hsh ⊢
  linarith only [hma,hsh,hlo]

end
end MooreDensity

