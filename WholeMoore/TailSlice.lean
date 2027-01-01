module

public import TailMass
public import Mathlib.Algebra.Field.ZMod
public import Rectangle

/-!
# Prime counts with a fixed square dividing q+1

The two-level sieve is specialized to a single row with the first
prime set empty. This yields a uniform bound with no appeal to a
prime number theorem for growing moduli.
-/

@[expose] public section
noncomputable section
namespace MooreDensity

open Finset Filter Asymptotics Real
open scoped Classical Topology

private def squareBit (d _u v p : ℕ) : ℝ := if d^2*v ≡ 1 [MOD p] then 1 else 0

private theorem square_bit_mean (d p : ℕ) (hp : p.Prime) (hd : ¬p ∣ d) (u : ℕ) :
    ∑ v ∈ range p, squareBit d u v p = (p:ℝ) * (1/(p:ℝ)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let a := (d:ZMod p)^2
  have ha : a ≠ 0 := pow_ne_zero _ (by rwa [ne_eq,ZMod.natCast_eq_zero_iff])
  have h (v : ℕ) (hv : v ∈ range p) :
      squareBit d u v p = if v = a⁻¹.val then 1 else 0 := by
    have he : d^2*v ≡ 1 [MOD p] ↔ v = a⁻¹.val := by
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_pow,Nat.cast_one]
      change a*(v:ZMod p) = 1 ↔ _
      constructor
      · intro hv'
        have h' := congrArg ZMod.val
          (show (v:ZMod p) = a⁻¹ from mul_left_cancel₀ ha (hv'.trans (mul_inv_cancel₀ ha).symm))
        rwa [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hv)] at h'
      · intro h'
        rw [h', ZMod.natCast_zmod_val,mul_inv_cancel₀ ha]
    simp only [squareBit,he]
  rw [sum_congr rfl h,sum_ite_eq',ite_eq_left (mem_range.mpr (ZMod.val_lt _)),
    one_div,mul_inv_cancel₀ (by exact_mod_cast hp.ne_zero)]

private theorem square_large (d E : ℕ) :
    Large (tailP d E) (fun p => 1/(p:ℝ)) (squareBit d) := by
  have h (p) (hp : p ∈ tailP d E) := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  refine ⟨h,?_,?_,?_,?_⟩
  · intro p hp
    exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (h p hp).two_le)⟩
  · intro p _ u v
    unfold squareBit
    split <;> simp
  · intro p _ u v w hv
    have he := hv.mul_left (d^2)
    have he' : d^2*v ≡ 1 [MOD p] ↔ d^2*w ≡ 1 [MOD p] :=
      ⟨fun h => he.symm.trans h, fun h => he.trans h⟩
    simp only [squareBit,he']
  · exact fun p hp => square_bit_mean d p (h p hp) (mem_filter.mp hp).2

/-- Primes larger than E for which the fixed square d² divides q+1. -/
def squareSlice (X E d : ℕ) : Finset ℕ :=
  X.primesLE.filter fun q => E < q ∧ d^2 ∣ q+1

theorem mem_squareSlice {X E d q : ℕ} :
    q ∈ squareSlice X E d ↔ q ≤ X ∧ q.Prime ∧ E < q ∧ d^2 ∣ q+1 := by
  rw [squareSlice,mem_filter,Nat.mem_primesLE,and_assoc]

theorem tail_mass_pos {d E : ℕ} (hE : 0<E) : 0 < tailMass d E :=
  lt_of_lt_of_le zero_lt_one (weightMass_ge_one hE (square_large d E).bound)

theorem square_slice_cost {X E d : ℕ} (hE : 0<E) :
    ((squareSlice X E d).card:ℝ) ≤
      3 * (↑((X+1)/d^2+1:ℕ):ℝ) / tailMass d E + 2*(E:ℝ)^4 := by
  let V := (X+1)/d^2+1
  let f (q : ℕ) : ℕ × ℕ := (0,(q+1)/d^2)
  let S := (squareSlice X E d).image f
  have hcard : S.card = (squareSlice X E d).card := by
    apply card_image_of_injOn
    intro q hq q' hq' hh
    have ht : (q+1)/d^2 = (q'+1)/d^2 := congrArg Prod.snd hh
    apply Nat.succ.inj
    exact (Nat.mul_div_cancel' (mem_squareSlice.mp hq).2.2.2).symm.trans
      ((congrArg (d^2 * ·) ht).trans (Nat.mul_div_cancel' (mem_squareSlice.mp hq').2.2.2))
  have ha : Small ∅ (fun _ => 0) (fun _ _ _ => 0) := by
    constructor <;> simp
  have hl : weightMass ∅ (fun _ => 0) 1 = 1 := by
    have he : shortSets ∅ 1 = {∅} := by ext s; simp [shortSets]; grind
    rw [weightMass,he,sum_singleton,score,prod_empty]
  have hh := rectangle_bound 1 V S ha (square_large d E) (by simp) (D:=1) (E:=E)
    (by decide) hE
  have hpass : ∀ w ∈ S, w.1 < 1 ∧ w.2 < V ∧
      (∀ p ∈ (∅ : Finset ℕ), (0:ℝ)=0) ∧ (∀ p ∈ tailP d E, squareBit d w.1 w.2 p = 0) := by
    intro w hw
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
    obtain ⟨hu,hp,ht,hd⟩ := mem_squareSlice.mp hq
    refine ⟨Nat.zero_lt_one,Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.succ_le_succ hu)),
      by simp,?_⟩
    intro p hp'
    obtain ⟨hpE,hpp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp').1
    apply ite_eq_right
    change ¬d^2*((q+1)/d^2) ≡ 1 [MOD p]
    rw [Nat.mul_div_cancel' hd]
    intro hm
    have hh := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (b:=0) (a:=q) hm)
    exact (ne_of_lt (hpE.trans_lt ht)) ((Nat.dvd_prime hp).mp hh |>.resolve_left hpp.ne_one)
  have h := hh hpass
  rw [hcard,hl,cost] at h
  unfold tailMass
  refine h.trans (le_of_eq ?_)
  unfold V
  push_cast
  ring

/-- Uniform estimate for one modulus at the eighth-root sieve level. -/
theorem square_slice_le {X E d : ℕ} (hX : 1<X) (hE : 0<E) (hXE : X < (E+1)^8)
    (hd : 0<d) (hdX : d^2 ≤ X) :
    ((squareSlice X E d).card:ℝ) ≤
      144*((X:ℝ)/log X)*((∑ a ∈ d.divisors, 1/(a:ℝ))/(d:ℝ)^2) + 2*(E:ℝ)^4 := by
  have hv : (↑((X+1)/d^2+1:ℕ):ℝ) ≤ 3*(X:ℝ)/(d:ℝ)^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    have ht := Nat.div_mul_le_self (X+1) (d^2)
    have h : ((X+1)/d^2+1)*d^2 ≤ 3*X := by rw [Nat.add_mul]; omega
    exact_mod_cast h
  let s := ∑ a ∈ d.divisors, 1/(a:ℝ)
  have hlog := log_pos (show (1:ℝ)<X by exact_mod_cast hX)
  have hj := tail_mass_pos (d:=d) hE
  have hm : 1/tailMass d E ≤ 16*s/log X := by
    apply (div_le_div_iff₀ hj hlog).mpr
    have hl := log_le_log (show (0:ℝ)<X by positivity)
      (show (X:ℝ) ≤ ((E:ℝ)+1)^8 by exact_mod_cast hXE.le)
    rw [log_pow] at hl
    have h := tail_mass d E hd hE
    unfold s
    push_cast at hl
    linarith
  refine (square_slice_cost hE).trans (add_le_add ?_ le_rfl)
  rw [div_eq_mul_one_div]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num)) hm
    (by positivity) (by positivity)).trans (le_of_eq ?_)
  unfold s
  ring

end MooreDensity
end
