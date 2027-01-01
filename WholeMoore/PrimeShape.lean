module

public import Endpoint
public import PlusBox
public import PlusEven
public import PlusLittle
public import PlusTransfer

/-!
# Restrictions on every larger feasible order at almost every prime predecessor
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open SharpMoore SharpMoore.General ProjectiveMoore Finset Asymptotics Filter Boundary
open scoped Classical Topology

/-- The two top orders or an odd square class size dividing the degree. -/
def allowed (k n : ℕ) : Prop :=
  n = 2*k^2 ∨ n = 2*(k^2-1) ∨
  ∃ a : ℕ, 1 < a ∧ a < k-1 ∧ Odd a ∧ IsSquare a ∧ a ∣ k ∧ n = 2*(k*(k-1)+a)

def Restricted (k : ℕ) : Prop :=
  17 ≤ k ∧ ∀ b : ℝ, Real.sqrt ((k:ℝ)-1) ≤ b → b ≤ Real.sqrt k →
    2*(k*(k-1)+1) ∈ sortedOrders k b ∧
    ∀ n ∈ sortedOrders k b, 2*(k*(k-1)+1) < n → allowed k n

theorem Exact.restrict {k : ℕ} (h : Exact k) : Restricted k :=
  ⟨h.1,fun b hl hu => ⟨(h.2 b hl hu).1,fun _ hn hgt =>
    False.elim (hgt.not_ge ((h.2 b hl hu).2 hn))⟩⟩

theorem classes {m a X : ℕ} (hm : Even m) (hu : m ≤ X) (hq : (2*m-1).Prime)
    (hev : m ∉ halfEvents X) (ho : ¬plusBad m) (ha : 1 < a) (ha' : a < 2*m-1)
    (hd : a ∣ 2*m*(2*m-1)) (D : Tests (2*m) a (2*m*(2*m-1)/a+1)) :
    Odd a ∧ IsSquare a ∧ a ∣ 2*m := by
  have ham : a ∣ 2*m := by
    obtain ⟨x,y,hx,hy,he⟩ := Nat.dvd_mul.mp hd
    rcases (Nat.dvd_prime hq).mp hy with rfl | rfl
    · simpa [← he] using (show x*1 ∣ 2*m by simpa using hx)
    · have hda : 2*m-1 ∣ a := by rw [← he]; exact dvd_mul_left _ _
      exact False.elim (ha'.not_ge (Nat.le_of_dvd (by omega) hda))
  have hx : Odd a := Nat.not_even_iff_odd.mp fun h =>
    hev (half_event ha ham (by omega) hu h D)
  refine ⟨hx,?_,ham⟩
  by_contra hn
  have ham' : a ∣ m := (Nat.coprime_two_right.mpr hx).dvd_of_dvd_mul_left ham
  obtain ⟨z,hz⟩ := ham'
  have hz' : Even z := by
    rw [hz] at hm
    exact (Nat.even_mul.mp hm).resolve_left (Nat.not_even_iff_odd.mpr hx)
  have hp : 0<z := Nat.pos_of_ne_zero fun he => by rw [he,mul_zero] at hz; omega
  exact ho ⟨a,z,hz,ha,hx,hz',hp,hn,plus_local (by rw [hz,mul_assoc]) ha hx hz' hp D⟩

theorem restriction {m X : ℕ} (hm : Even m) (hs : 9 ≤ m) (hu : m ≤ X)
    (hq : (2*m-1).Prime) (hev : m ∉ halfEvents X) (ho : ¬plusBad m) :
    Restricted (2*m) := by
  refine ⟨by omega,?_⟩
  intro b hl hb
  have h2 : 2 ≤ 2*m := by omega
  have he : 2*m-1+1 = 2*m := by omega
  have he' : 2*m*(2*m-1)+2*m = (2*m)^2 := by
    rw [← mul_add_one,he,sq]
  rw [sorted_eq h2]
  constructor
  · have hlo : Real.sqrt (↑(2*m-1:ℕ)) ≤ b := by
      rw [Nat.cast_sub (by omega),Nat.cast_one]
      exact hl
    have hp := projective_power hq.isPrimePow hlo
    rw [he,show (2*m-1)^2+(2*m-1)+1 = 2*m*(2*m-1)+1 by
      nlinarith [congrArg (· * (2*m-1)) he]] at hp
    exact hp
  · rintro n ⟨V,hv,G,hg,hc,hr,hb',rfl⟩ hn
    have := hc.nonempty
    obtain ⟨a,ha,ha',hd,hcard,D⟩ := near_tests G (by omega) (.inr (by omega)) hr
      (fun v t hv hzero ev => (hb' v t hv hzero ev).trans hb) (by omega)
    rw [hcard]
    by_cases he₁ : a = 2*m
    · left
      rw [he₁,he',mul_comm]
    by_cases he₂ : a = 2*m-1
    · exact Or.inr (Or.inl (by omega))
    have hh : 1 < a := by omega
    have hh' : a < 2*m-1 := by omega
    obtain ⟨H₁,H₂,H₃⟩ := classes hm hu hq hev ho hh hh' hd D
    exact Or.inr (Or.inr ⟨a,hh,hh',H₁,H₂,H₃,rfl⟩)

theorem odd_restriction : Sparse (fun m => Odd m ∧ ¬Restricted (2*m)) :=
  sparse_failure.mono fun _ h => ⟨h.1,fun he => h.2 he.restrict⟩

theorem even_restriction : Sparse (fun m => Even m ∧ ¬Restricted (2*m)) := by
  have hod := plus_little Plus.uniform_box
  unfold Sparse at hod ⊢
  have hc : (fun _ : ℕ => (1:ℝ)) =o[atTop] (fun X : ℕ => (X:ℝ)/Real.log X) := by
    apply (isLittleO_iff_tendsto' ?_).mpr
    · simpa only [Function.comp_def,id_eq,one_div_div] using
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    · filter_upwards [eventually_gt_atTop 1] with X hx
      have hl := Real.log_pos (show (1:ℝ)<X by exact_mod_cast hx)
      exact fun h => ((div_pos (by positivity : 0 < (X:ℝ)) hl).ne' h).elim
  have ht := ((hc.const_mul_left 9).add half_little).add hod
  apply IsBigO.trans_isLittleO _ ht
  apply isBigO_of_le
  intro X
  have hi : selected (fun m => Even m ∧ ¬Restricted (2*m)) X ⊆
      (range 9 ∪ halfEvents X) ∪ selected plusBad X := by
    intro m h
    simp only [selected,mem_filter] at h
    obtain ⟨h₁,hq,hm,hb⟩ := h
    simp only [mem_union,mem_range,selected,mem_filter]
    by_contra! H
    obtain ⟨⟨hs,he⟩,ho⟩ := H
    exact hb (restriction hm (by omega) (mem_Icc.mp h₁).2 hq he (ho h₁ hq))
  have h := card_le_card hi
  have h₁ := card_union_le (range 9) (halfEvents X)
  have h₂ := card_union_le (range 9 ∪ halfEvents X) (selected plusBad X)
  rw [card_range] at h₁
  simp only [Real.norm_eq_abs,mul_one]
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  exact_mod_cast (show (selected (fun m => Even m ∧ ¬Restricted (2*m)) X).card ≤
    9+(halfEvents X).card + (selected plusBad X).card by omega)

/-- A density-one restriction on all orders above the plane value. -/
theorem almost_all_restricted :
    Tendsto (fun X : ℕ =>
      ((X.primesLE.filter (fun q => Restricted (q+1))).card:ℝ) / X.primeCounting)
      atTop (𝓝 1) :=
  all_prime_ratio odd_restriction even_restriction

end
end MooreDensity

