module

public import WidePrefilter
public import Orthogonal
public import Box

/-!
# Combining the middle tests at all first-power prime factors

Each tested prime divides the fixed coordinate m to exact order one.
CRT gives the complete mean modulo the product of the distinct prime
factors, and repeating both periods gives the same mean modulo m.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox
open Finset
open scoped Classical

def preProduct (e n : ℤ) (m u y v : ℕ) : Finset (ℕ × ℕ) :=
  (range m ×ˢ range m).filter fun z =>
    ∀ p ∈ m.primeFactors, p ≠ 2 → ¬p^2 ∣ m →
      middlePass e n p (↑(u+z.1*y+z.2*v:ℕ)) y

private def preLocal (e n : ℤ) (m u y v i j p : ℕ) : ℝ :=
  if p ≠ 2 → ¬p^2 ∣ m → middlePass e n p (↑(u+i*y+j*v:ℕ)) y then 1 else 0

private theorem preLocal_period (e n : ℤ) (m u y v i j i' j' p : ℕ)
    (hi : i ≡ i' [MOD p]) (hj : j ≡ j' [MOD p]) :
    preLocal e n m u y v i j p = preLocal e n m u y v i' j' p := by
  have hr : u+i*y+j*v ≡ u+i'*y+j'*v [MOD p] :=
    ((hi.mul_right y).add_left u).add (hj.mul_right v)
  unfold preLocal
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hr]

private theorem pre_range (p : ℕ) [Fact p.Prime] (F : ZMod p → ℝ) :
    (∑ i ∈ range p, F i) = ∑ i, F i := by
  apply sum_bij (fun (t : ℕ) _ => (t:ZMod p)) (fun _ _ => mem_univ _)
  · intro a ha b hb h
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  · intro a _
    exact ⟨a.val,mem_range.mpr (ZMod.val_lt a),ZMod.natCast_zmod_val a⟩
  · exact fun _ _ => rfl

private theorem preLocal_sum (e n : ℤ) (m u y v p : ℕ) (hp : p ∈ m.primeFactors)
    (hy : y.Coprime m) (he : e=1 ∨ e= -1) (hn : n=1 ∨ n= -1) :
    (∑ i ∈ range p, ∑ j ∈ range p, preLocal e n m u y v i j p) ≤
      (p:ℝ)^2*(if p^2 ∣ m then 1 else 1/4+2/(p:ℝ)) := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨hp'⟩
  have hy' : (y:ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact hp'.coprime_iff_not_dvd.mp (hy.of_dvd_right (Nat.dvd_of_mem_primeFactors hp)).symm
  by_cases hh : p^2 ∣ m
  · simp [preLocal,hh]; rw [sq]
  rw [ite_eq_right hh]
  by_cases h2 : p = 2
  · subst p
    norm_num [preLocal, sum_const]
  apply le_trans _ (prePairs_bound e n p h2 he hn u y v hy')
  unfold prePairs
  rw [← sum_boole,Fintype.sum_prod_type]
  let F (i j : ZMod p) := passBit e n p ((u:ZMod p)+i*y+j*v) y
  change _ ≤ ∑ i, ∑ j, F i j
  rw [← pre_range p (fun i => ∑ j, F i j)]
  apply sum_le_sum
  intro i _
  rw [← pre_range p (F i)]
  apply sum_le_sum
  intro j _
  exact le_of_eq (by simp [preLocal,h2,hh,F,passBit])

private theorem repeat_two (F : ℕ → ℕ → ℝ) (d q : ℕ)
    (hper : ∀ i j i' j', i ≡ i' [MOD d] → j ≡ j' [MOD d] → F i j = F i' j') :
    (∑ i ∈ range (d*q), ∑ j ∈ range (d*q), F i j) =
      (q:ℝ)^2 * (∑ i ∈ range d, ∑ j ∈ range d, F i j) := by
  have hj (i : ℕ) : Period d (F i) := fun j j' h => hper i j i j' rfl h
  have hi : Period d (fun i => ∑ j ∈ range d, F i j) := by
    intro i i' h
    exact sum_congr rfl fun j _ => hper i j i' j h rfl
  simp only [sum_periods (hj _),← mul_sum,sum_periods hi,sq,mul_assoc]

theorem preProduct_bound (e n : ℤ) (m u y v : ℕ) (_hm : 0 < m)
    (hy : y.Coprime m) (he : e=1 ∨ e= -1) (hn : n=1 ∨ n= -1) :
    ((preProduct e n m u y v).card:ℝ) ≤
      (m:ℝ)^2 * ∏ p ∈ m.primeFactors, (if p^2 ∣ m then 1 else 1/4+2/(p:ℝ)) := by
  let f := preLocal e n m u y v
  let s := m.primeFactors
  let D := ∏ p ∈ s, p
  let F (i j : ℕ) := ∏ p ∈ s, f i j p
  have hcard : ((preProduct e n m u y v).card:ℝ) = ∑ i ∈ range m, ∑ j ∈ range m, F i j := by
    unfold preProduct
    rw [← sum_boole,sum_product]
    simp only [F,f,s,preLocal,prod_boole]
  have hprime (p) (hp : p ∈ s) := Nat.prime_of_mem_primeFactors hp
  have hper (i j i' j' : ℕ) (hi : i ≡ i' [MOD D]) (hj : j ≡ j' [MOD D]) :
      F i j = F i' j' := by
    apply prod_congr rfl
    intro p hp
    have hd : p ∣ D := dvd_prod_of_mem id hp
    exact preLocal_period e n m u y v _ _ _ _ p (hi.of_dvd hd) (hj.of_dvd hd)
  have hcrt : (∑ i ∈ range D, ∑ j ∈ range D, F i j) =
      ∏ p ∈ s, ∑ i ∈ range p, ∑ j ∈ range p, f i j p :=
    crt_prod_two id f s (fun p hp => (hprime p hp).pos)
      (fun p hp q hq h => (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr h)
      (fun p _ i j i' j' hi hj => preLocal_period e n m u y v i j i' j' p hi hj)
  have hpos (p : ℕ) (_hp : p ∈ s) : 0 ≤ ∑ i ∈ range p, ∑ j ∈ range p, f i j p := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    unfold f preLocal
    split <;> norm_num
  obtain ⟨q,hq⟩ := Nat.prod_primeFactors_dvd m
  have heq : m = D*q := hq
  have hh : (∑ i ∈ range m, ∑ j ∈ range m, F i j) =
      (q:ℝ)^2 * (∑ i ∈ range D, ∑ j ∈ range D, F i j) := by
    simpa only [← heq] using repeat_two F D q hper
  rw [hcard,hh,hcrt]
  apply le_trans (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ hpos (fun p hp => preLocal_sum e n m u y v p hp hy he hn)) (by positivity))
  rw [prod_mul_distrib,prod_pow,← Nat.cast_prod,← mul_assoc,← mul_pow,
    show (q:ℝ)*(↑(∏ p ∈ s, p):ℝ) = (m:ℝ) by
      exact_mod_cast ((mul_comm q D).trans heq.symm)]

end MooreDensity.DetBox
end
