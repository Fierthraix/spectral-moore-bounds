module

public import SignedGraph
public import Signed35
/-!
# A five-prime degree certified by one signed vector and one quotient test
-/

@[expose] public section
namespace MooreArithmetic
noncomputable section
open Matrix SharpMoore SharpMoore.General


/-- If there is just one surviving side, a single prime can eliminate it. -/
theorem one_vector_plateau {r k c p : ℕ} (hr : 5 ≤ r) (ho : Odd r) (hk : k=2^r+1)
    (hs : Squarefree k) (hc : c ∣ k) (hc' : SignedCertificate k c)
    (hp : p.Prime) (hp2 : p ≠ 2) (hf : OddFactor p ((k:ℤ) - classSize k c))
    (hn : ¬ IsSquare (classSize k c : ZMod p)) : Plateau k := by
  refine conclude (two_power_info hr hk).1 ?_ ?_
  · rw [hk,Nat.add_sub_cancel]
    exact Nat.prime_two.isPrimePow.pow (show r ≠ 0 by omega)
  intro a ha hu hd E
  obtain ⟨_,_,_,_,hb⟩ := proper_classes hr ho hk ha hu hd E
  have he := from_one_vector hr ho hk hs hc hc' ha hu hd E
  rw [←he] at hf hn
  let : Fact p.Prime := ⟨hp⟩
  let b := k*(k-1)/a+1
  have hodd : Odd ((b+1)/2) := Nat.odd_iff.mpr (by unfold b; omega)
  have ht := (E.reduced p hp2 ((b+1)/2) (by unfold b; omega) hf).1
  rw [hodd.neg_one_pow] at ht
  exact hn (by simpa using ht)

theorem binary35 : Plateau (2^35+1) := by
  change Plateau 34359738369
  obtain ⟨hs,hc⟩ := signed35
  obtain ⟨hp,he,hu,hn⟩ := quotient35
  refine one_vector_plateau (r:=35) (by decide) (by decide) (by decide) hs
    (by decide) hc hp (by decide) ?_ ?_
  · rw [show classSize 34359738369 40758883 = 843 by decide,
      ← Nat.cast_sub (by decide : 843 ≤ 34359738369)]
    exact nat_factor he hu
  · rw [show classSize 34359738369 40758883 = 843 by decide]
    exact_mod_cast hn

end
end MooreArithmetic

