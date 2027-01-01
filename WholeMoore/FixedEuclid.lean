module

public import FixedPairs
public import Mathlib.NumberTheory.PythagoreanTriples

/-!
# Positive Euclidean parameters for the triple alternative

At a fixed primitive triple, the allowed degrees lie in a single
progression modulo 4 n² t². This is a necessary condition on degrees.
It makes no incidence or graph existence assertion.
-/

@[expose] public section
namespace MooreDensity.DetBox

variable {k a s t n : ℕ}

theorem euclid_legs (hs : 0 < s) (ht : 0 < t) (hcop : Nat.Coprime s t)
    (ho : Odd t) (he : s^2+t^2 = n^2) :
    ∃ d e : ℕ, 0 < e ∧ e < d ∧ Nat.Coprime d e ∧ Odd (d+e) ∧
      s = 2*d*e ∧ t = d^2-e^2 ∧ n = d^2+e^2 := by
  have hh : PythagoreanTriple (t:ℤ) s n := by
    unfold PythagoreanTriple
    exact_mod_cast (show t*t+s*s=n*n by rw [add_comm,← sq,← sq,← sq,he])
  have hc : Int.gcd (t:ℤ) s = 1 := by rw [Int.gcd_natCast_natCast]; exact hcop.symm
  have hn : 0 < n := by nlinarith
  have hot := Nat.odd_iff.mp ho
  obtain ⟨d,e,ht',hs',hn',hc',hp,hd⟩ :=
    hh.coprime_classification' hc (by omega) (by omega)
  have he' : 0 < e := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℤ) ≤ 2*d) h
    omega
  have hed : e < d := by
    by_contra! h
    have := pow_le_pow_left₀ hd h 2
    omega
  lift d to ℕ using hd
  lift e to ℕ using he'.le
  have hde : e < d := by exact_mod_cast hed
  rw [Int.gcd_natCast_natCast] at hc'
  refine ⟨d,e,by omega,hde,hc',Nat.odd_iff.mpr (by omega),?_,?_,?_⟩
  · exact_mod_cast hs'
  · have heq : t+e^2 = d^2 := by exact_mod_cast (eq_sub_iff_add_eq.mp ht')
    omega
  · exact_mod_cast hn'

/-- The numerical upper bound coming from the cutoff T. -/
def eligible (T d e : ℕ) : Prop :=
  0 < e ∧ e < d ∧ Nat.Coprime d e ∧ Odd (d+e) ∧
    (T+1)*(2*d*e)^2 ≤ (d^2-e^2)^2

instance (T d e : ℕ) : Decidable (eligible T d e) := by
  unfold eligible
  infer_instance

structure TripleResidues (n t k : ℕ) : Prop where
  cop : Nat.Coprime n t
  oddn : Odd n
  oddt : Odd t
  degree : k%4 = 3
  divides : n^2 ∣ k
  prev : k ≡ 1 [MOD t^2]

theorem TripleResidues.same {k' : ℕ} (h : TripleResidues n t k)
    (h' : TripleResidues n t k') : k ≡ k' [MOD 4*(n*t)^2] := by
  have hc : Nat.Coprime 4 ((n*t)^2) :=
    (Nat.coprime_two_left.mpr (h.oddn.mul h.oddt)).pow 2 2
  apply (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
  refine ⟨h.degree.trans h'.degree.symm,?_⟩
  rw [mul_pow]
  exact (Nat.modEq_and_modEq_iff_modEq_mul (h.cop.pow 2 2)).mp
    ⟨(Nat.modEq_zero_iff_dvd.mpr h.divides).trans (Nat.modEq_zero_iff_dvd.mpr h'.divides).symm,
      h.prev.trans h'.prev.symm⟩

theorem Pythagorean.euclid {T : ℕ} (h : Pythagorean k a) (ht : (T+2)*(k-a) ≤ k) :
    ∃ d e, eligible T d e ∧ TripleResidues (d^2+e^2) (d^2-e^2) k := by
  obtain ⟨s,t,n,x,hs,ht1,_,hx,hc,_,ho,hno,he,hx4,hk,ha,hm⟩ := h
  obtain ⟨d,e,hp,hlt,hcop,hoe,hs',ht',hn'⟩ :=
    euclid_legs hs (by omega) hc ho he
  refine ⟨d,e,⟨hp,hlt,hcop,hoe,?_⟩,?_⟩
  · rw [← hs',← ht']
    rw [hk,ha,← he,Nat.mul_add,Nat.add_sub_cancel] at ht
    have hh : (T+2)*s^2 ≤ s^2+t^2 := by
      apply Nat.le_of_mul_le_mul_left _ hx
      rw [Nat.mul_left_comm, Nat.mul_add]
      exact ht
    rw [show T+2=T+1+1 by omega,Nat.add_mul,one_mul] at hh
    omega
  · rw [← hn',← ht']
    have hct : Nat.Coprime n t := by
      have hct' : Nat.Coprime (n^2) (t^2) := by
        rw [← he]
        exact Nat.coprime_add_self_left.mpr (hc.pow 2 2)
      exact hct'.of_dvd (dvd_pow_self _ (by decide)) (dvd_pow_self _ (by decide))
    refine ⟨hct,hno,ho,?_,hk ▸ dvd_mul_left _ _,?_⟩
    · have hno' : n^2 % 4 = 1 := by
        have hn2 := Nat.odd_iff.mp hno
        rw [Nat.pow_mod]
        rcases (show n%4=1 ∨ n%4=3 by omega) with h₁|h₁ <;> rw [h₁]
      rw [hk,Nat.mul_mod,hx4,hno']
    · rw [hk,← he,mul_comm,add_mul]
      apply Nat.ModEq.trans _ hm
      exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (t^2) x)).add_left (s^2*x))
        |>.trans (by rw [add_zero])

def rootCut (T : ℕ) := (T+1).sqrt+1

theorem rootCut_two (T : ℕ) : 2 ≤ rootCut T := by
  have h := Nat.sqrt_pos.mpr (by omega : 0 < T+1)
  unfold rootCut
  omega

theorem eligible.size {T d e : ℕ} (h : eligible T d e) :
    rootCut T * e < d := by
  obtain ⟨hp,he,_,_,ht⟩ := h
  have hc : rootCut T ^ 2 ≤ 4*(T+1) := by
    have hs := Nat.sqrt_pos.mpr (by omega : 0 < T+1)
    have hc : rootCut T ≤ 2 * (T+1).sqrt := by unfold rootCut; omega
    refine (Nat.pow_le_pow_left hc 2).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_left 4 (Nat.sqrt_le' _)
  have hde : e^2 < d^2 := Nat.pow_lt_pow_left he (by decide)
  have hed : 0 < e^2 := by positivity
  have h₁ : (d^2-e^2)^2 < (d^2)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have h₂ : (rootCut T * e)^2 * d^2 < d^2 * d^2 := by
    calc
      _ = rootCut T ^ 2 * (e^2 * d^2) := by ring
      _ ≤ 4*(T+1) * (e^2 * d^2) := Nat.mul_le_mul_right _ hc
      _ = (T+1)*(2*d*e)^2 := by ring
      _ ≤ _ := ht
      _ < _ := by rwa [← sq (d^2)]
  have h₃ := lt_of_mul_lt_mul_right h₂ (Nat.zero_le _)
  exact lt_of_not_ge fun hn => h₃.not_ge (Nat.pow_le_pow_left hn 2)

theorem eligible.area {T d e : ℕ} (h : eligible T d e) :
    (d^2+e^2)*(d^2-e^2) = d^4-e^4 ∧ 15*d^4 ≤ 16*(d^4-e^4) := by
  have h₁ : 2*e ≤ d := (Nat.mul_le_mul_right _ (rootCut_two T)).trans h.size.le
  have h₂ := Nat.pow_le_pow_left h₁ 4
  rw [mul_pow] at h₂
  norm_num at h₂
  constructor
  · have h₃ := Nat.pow_le_pow_left h.2.1.le 2
    have h₄ := congrArg (fun z => (d^2+e^2)*z) (Nat.sub_add_cancel h₃)
    have heq : (d^2+e^2)*(d^2-e^2) + e^4 = d^4 := by nlinarith
    omega
  · omega

end MooreDensity.DetBox
