module

public import WeightMass

/-!
# A rectangular product estimate with the long-variable cancellation retained
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open Finset

def Period (n : ℕ) (f : ℕ → ℝ) := ∀ i j : ℕ, i ≡ j [MOD n] → f i = f j
def avg (n : ℕ) (f : ℕ → ℝ) := (∑ i ∈ range n, f i) / n

variable {d e : ℕ} {f h : ℕ → ℝ}

theorem avg_mul (hd : 0<d) (he : 0<e) (hc : d.Coprime e)
    (hf : Period d f) (hh : Period e h) :
    avg (d*e) (fun i => f i * h i) = avg d f * avg e h := by
  unfold avg
  rw [Nat.cast_mul,div_mul_div_comm, sum_mul_sum]
  congr 1
  rw [← sum_product' (range d) (range e) (fun i j => f i * h j)]
  apply sum_bij (fun k _ => (k%d,k%e))
  · intro k _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt k hd), mem_range.mpr (Nat.mod_lt k he)⟩
  · intro i hi j hj h
    have ht : i ≡ j [MOD d*e] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
    exact ht.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨k,hk⟩ := Nat.chineseRemainder hc a b
    refine ⟨k%(d*e),mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
    have hh := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr (Nat.mod_modEq k (d*e))
    exact Prod.ext (Eq.trans (hh.1.trans hk.1) (Nat.mod_eq_of_lt (mem_range.mp ha)))
      (Eq.trans (hh.2.trans hk.2) (Nat.mod_eq_of_lt (mem_range.mp hb)))
  · intro k _
    exact congrArg₂ (· * ·) (hf _ _ (Nat.mod_modEq k d).symm)
      (hh _ _ (Nat.mod_modEq k e).symm)

theorem bounded_sum (hb : ∀ i, |f i| ≤ 1) (n : ℕ) :
    |∑ i ∈ range n, f i| ≤ n := by
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s:=range n)
    (fun i _ => hb i)).trans (by simp))

theorem bounded_avg (hd : 0<d) (hb : ∀ i, |f i| ≤ 1) : |avg d f| ≤ 1 := by
  rw [avg, abs_div, Nat.abs_cast,div_le_one (by positivity)]
  exact bounded_sum hb _

theorem sum_periods (hf : Period d f) (q : ℕ) :
    ∑ i ∈ range (d*q), f i = (q:ℝ)*∑ i ∈ range d, f i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    exact hf _ _ ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d q)).add_right i
      |>.trans (by rw [zero_add]))

theorem periodic_upper (hd : 0 < d) (hf : Period d f) (hb : ∀ i, |f i| ≤ 1) (N : ℕ) :
    (∑ i ∈ range N, f i) ≤ (N:ℝ)*avg d f + 2*(d:ℝ) := by
  have hq : N=d*(N/d)+N%d := (Nat.div_add_mod N d).symm
  have hs := bounded_sum (f:=fun i => f (d*(N/d)+i)) (fun i => hb _) (N%d)
  have h₁ : ((N%d:ℕ):ℝ) < d := by exact_mod_cast Nat.mod_lt N hd
  have h₂ := (abs_le.mp (bounded_avg hd hb)).1
  have h₃ : (d:ℝ)*avg d f = ∑ i ∈ range d, f i := by
    rw [avg,mul_div_cancel₀ _ (by positivity)]
  have hn : (N:ℝ) = d*(↑(N/d:ℕ):ℝ) + ↑(N%d:ℕ) := by exact_mod_cast hq
  conv_lhs => rw [hq, sum_range_add, sum_periods hf, ← h₃]
  conv_rhs => rw [hn]
  have ht := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (N%d))
  linarith [(abs_le.mp hs).2]

/-- The cancellation in the second coordinate survives any aspect ratio.
The boundary cost in the first coordinate carries the small mean β. -/
theorem box_upper {F G : ℕ → ℕ → ℝ} {α β : ℝ}
    (hd : 0 < d) (he : 0 < e) (hc : d.Coprime e)
    (hF₁ : ∀ v, Period d (fun u => F u v))
    (hF₂ : ∀ u, Period d (F u))
    (hG : ∀ u, Period e (G u))
    (hbF : ∀ u v, |F u v| ≤ 1) (hbG : ∀ u v, |G u v| ≤ 1)
    (hα : avg d (fun u => avg d (F u)) = α) (hβ : ∀ u, avg e (G u) = β)
    (h₀ : 0 ≤ β) (U V : ℕ) :
    ∑ u ∈ range U, ∑ v ∈ range V, F u v * G u v ≤
      ((U:ℝ)*α + 2*d) * V * β + U*(2*(d:ℝ)*e) := by
  have hh (u : ℕ) :
      ∑ v ∈ range V, F u v * G u v ≤ avg d (F u)*V*β + 2*(d:ℝ)*e := by
    let f := fun v => F u v * G u v
    have hp : Period (d*e) f := by
      intro i j h
      obtain ⟨h₁,h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr h
      exact congrArg₂ (· * ·) (hF₂ u i j h₁) (hG u i j h₂)
    have hb (i) : |f i| ≤ 1 := by
      unfold f
      rw [abs_mul]
      exact (mul_le_mul (hbF u i) (hbG u i) (abs_nonneg _) zero_le_one).trans (by simp)
    have hw := periodic_upper (Nat.mul_pos hd he) hp hb V
    unfold f at hw
    rw [avg_mul hd he hc (hF₂ u) (hG u),hβ,Nat.cast_mul] at hw
    linarith
  have hp : Period d (fun u => avg d (F u)) := by
    intro i j h
    dsimp only
    rw [show F i = F j from funext (fun v => hF₁ v i j h)]
  have h := periodic_upper hd hp (fun u => bounded_avg hd (hbF u)) U
  rw [hα] at h
  refine (sum_le_sum (fun u _ => hh u)).trans ?_
  rw [sum_add_distrib,← sum_mul,← sum_mul,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) h₀) le_rfl

variable {ι κ : Type}

theorem join_avg (U V : ℕ) (S : Finset ι) (T : Finset κ)
    (F : ι → ℕ → ℕ → ℝ) (G : κ → ℕ → ℕ → ℝ)
    (α : ι → ℝ) (β : κ → ℝ) (d : ι → ℕ) (e : κ → ℕ)
    (D E : ℕ)
    (hF : ∀ i ∈ S, 0 < d i ∧ d i ≤ D ∧ (∀ v, Period (d i) (fun u => F i u v)) ∧
        (∀ u, Period (d i) (F i u)) ∧ (∀ u v, |F i u v| ≤ 1) ∧
        avg (d i) (fun u => avg (d i) (F i u)) = α i)
    (hG : ∀ j ∈ T, 0 < e j ∧ e j ≤ E ∧ (∀ u, Period (e j) (G j u)) ∧
        (∀ u v, |G j u v| ≤ 1) ∧ (∀ u, avg (e j) (G j u) = β j) ∧ 0 ≤ β j)
    (hc : ∀ i ∈ S, ∀ j ∈ T, (d i).Coprime (e j)) :
    ∑ u ∈ range U, ∑ v ∈ range V, (∑ i ∈ S, F i u v) * (∑ j ∈ T, G j u v) ≤
      ((U:ℝ)*(∑ i ∈ S, α i) + S.card*(2*D:ℝ))*V*(∑ j ∈ T, β j) +
        S.card*(T.card*((U:ℝ)*(2*D*E))) := by
  have pair (i : ι) (hi : i ∈ S) (j : κ) (hj : j ∈ T) :
      ∑ u ∈ range U, ∑ v ∈ range V, F i u v * G j u v ≤
        ((U:ℝ)*α i+2*D)*V*β j + U*(2*(D:ℝ)*E) := by
    obtain ⟨hd,hd',hf,hf',hb,ha⟩ := hF i hi
    obtain ⟨he,he',hg,hb',hh,hβ⟩ := hG j hj
    refine (box_upper hd he (hc i hi j hj) hf hf' hg hb hb' ha hh hβ U V).trans ?_
    have hd'' : (d i:ℝ) ≤ D := by exact_mod_cast hd'
    have he'' : (e j:ℝ) ≤ E := by exact_mod_cast he'
    gcongr
  have sw {A B : Type} (s : Finset A) (t : Finset B)
      (k : ℕ → ℕ → A → B → ℝ) :
      (∑ u ∈ range U, ∑ v ∈ range V, ∑ i ∈ s, ∑ j ∈ t, k u v i j) =
      (∑ i ∈ s, ∑ j ∈ t, ∑ u ∈ range U, ∑ v ∈ range V, k u v i j) := by
    simp_rw [←sum_product' (range U) (range V), ←sum_product' s t]
    rw [sum_comm]
  simp_rw [sum_mul_sum]
  rw [sw S T (fun u v i j => F i u v * G j u v)]
  refine (sum_le_sum fun i hi => sum_le_sum fun j hj => pair i hi j hj).trans ?_
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
  exact le_rfl

end
end MooreDensity

