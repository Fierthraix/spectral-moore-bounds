module

public import PrimeCuts
public import SignedFamily
/-!
# A bound on all exceptional orders in terms of a binary kernel
-/

@[expose] public section
namespace MooreArithmetic
noncomputable section
open Matrix SharpMoore SharpMoore.General


variable {k a r d c : ℕ}

/-- The two possible orientations are distinguished by the product modulo four. -/
def classSize (k y : ℕ) := if y%4=1 then y else k/y

def SignedConditions (k y : ℕ) := ∀ p : ℕ, p.Prime → p ∣ k → ¬ p ∣ k / p →
      (p ∣ y → IsSquare (-(↑(k / y) : ZMod p))) ∧
      (¬ p ∣ y → IsSquare (↑y : ZMod p))

theorem choose_side (hr : 5 ≤ r) (ho : Odd r) (hk : k=2^r+1)
    (ha : 1 < a) (hu : a ≤ k) (hd : a ∣ k*(k-1)) (E : Strong k a (k*(k-1)/a+1)) :
    ∃ y : ℕ, y ∣ k ∧ 1 < y ∧ SignedConditions k y ∧ a = classSize k y := by
  obtain ⟨_,hlt,hd',hao,hb⟩ := proper_classes hr ho hk ha hu hd E
  obtain ⟨hk17,hk4⟩ := two_power_info hr hk
  let z := k/a
  have haz : a*z=k := Nat.mul_div_cancel' hd'
  have hz : 1 < z := by
    by_contra! h
    interval_cases z <;> simp_all
  have hzd : z ∣ k := ⟨a, by rw [mul_comm, haz]⟩
  have hkza : k/z = a := Nat.div_eq_of_eq_mul_left (by omega) haz.symm
  have he : k*(k-1)/a+1=z*(k-1)+1 := by
    rw [mul_comm k, Nat.mul_div_assoc _ hd', mul_comm (k-1)]
  have step (p : ℕ) (hp : p.Prime) (hdp : p ∣ k) (hnp : ¬p ∣ k/p) := by
    let : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by rintro rfl; omega
    have hf := nat_factor (p:=p) (d:=k) (v:=0) (by simpa using (Nat.mul_div_cancel' hdp).symm) hnp
    exact split_signs E hk4 hb hao he p hp2 hf hdp
  by_cases h : a%4=1
  · refine ⟨a,hd',ha,?_,by simp [classSize,h]⟩
    intro p hp hdp hnp
    have ht := step p hp hdp hnp
    simp only [h,ite_true,one_mul] at ht
    exact ⟨fun _ => ht.1,ht.2⟩
  · have hz4 : z%4 ≠ 1 := by
      intro hz1
      rw [←haz, Nat.mul_mod,hz1,mul_one,Nat.mod_mod] at hk4
      exact h hk4
    refine ⟨z,hzd,hz,?_,by simp [classSize,hz4,hkza]⟩
    intro p hp hdp hnp
    have ht := step p hp hdp hnp
    simp only [h,ite_false,neg_one_mul,neg_neg] at ht
    refine ⟨fun hz' => ?_,fun _ => ht.1⟩
    rw [hkza]
    apply ht.2
    rintro ⟨t,ht'⟩
    apply hnp
    rw [←haz,ht',mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
    exact dvd_mul_of_dvd_right hz' t

theorem from_one_vector (hr : 5 ≤ r) (ho : Odd r) (hk : k=2^r+1)
    (hs : Squarefree k) (hc : c ∣ k) (hc' : SignedCertificate k c)
    (ha : 1 < a) (hu : a ≤ k) (hd : a ∣ k*(k-1)) (E : Strong k a (k*(k-1)/a+1)) :
    a = classSize k c := by
  obtain ⟨y,hy,h1,hres,he⟩ := choose_side hr ho hk ha hu hd E
  rw [signed_cut_unique hs hc hc' hy h1 hres] at he
  exact he

def candidateClasses (U : Matrix k.primeFactors (Fin d) (ZMod 2)) : Finset ℕ :=
  (signedCandidates U).image (classSize k)

theorem class_mem (hr : 5 ≤ r) (ho : Odd r) (hk : k=2^r+1)
    (hs : Squarefree k) {U : Matrix k.primeFactors (Fin d) (ZMod 2)}
    (hc : FamilyCertificate k U)
    (ha : 1 < a) (hu : a ≤ k) (hd : a ∣ k*(k-1)) (E : Strong k a (k*(k-1)/a+1)) :
    a ∈ candidateClasses U := by
  obtain ⟨y,hy,h1,hres,he⟩ := choose_side hr ho hk ha hu hd E
  exact Finset.mem_image.mpr ⟨y,signed_cut_mem hs hc hy h1 hres,he.symm⟩

theorem certificate_plateau (hr : 5 ≤ r) (ho : Odd r) (hk : k=2^r+1)
    (hs : Squarefree k) {U : Matrix k.primeFactors (Fin d) (ZMod 2)}
    (hc : FamilyCertificate k U)
    (ht : ∀ a ∈ candidateClasses U, 3 < a → a < k → a ∣ k →
      Strong k a (k*(k-1)/a+1) → False) : Plateau k := by
  refine conclude (two_power_info hr hk).1 ?_ ?_
  · rw [hk,Nat.add_sub_cancel]
    exact Nat.prime_two.isPrimePow.pow (show r ≠ 0 by omega)
  · intro a ha hu hd E
    obtain ⟨h3,ha',hd',_⟩ := proper_classes hr ho hk ha hu hd E
    exact ht a (class_mem hr ho hk hs hc ha hu hd E) h3 ha' hd' E

end
end MooreArithmetic

