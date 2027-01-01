module

public import FixedVariance
public import FixedLocal
public import SignedAP

/-!
# Density of exceptional records with one bounded pair

The exact-divisor argument applies to k for three square conditions
and to v k + x for the fourth. A fixed affine change preserves zero
density. There is no restriction on the size of the other pair or on
the ratio y/u.
-/

@[expose] public section
noncomputable section
namespace MooreDensity.DetBox

open Filter Finset
open scoped Topology Classical

private def suspect (M : ℕ) (z : ℤ) (n : ℕ) : Prop :=
  ¬IsSquare z ∧ ∀ p : ℕ, [Fact p.Prime] → M < p → p ∣ n → ¬p^2 ∣ n → IsSquare (z:ZMod p)

private theorem suspect_zero (M : ℕ) (z : ℤ) : DensityZero (suspect M z) := by
  by_cases hz : IsSquare z
  · exact zero_impossible fun _ h => h.1 hz
  obtain ⟨q,b,N,hq,hb,hn⟩ := signed_progression hz
  let _ : NeZero q := ⟨hq.ne'⟩
  apply zero_of_ap hb (max M N)
  rintro n hs p hp hc hl ⟨hd,hh⟩
  let _ : Fact p.Prime := ⟨hp⟩
  exact hn p hp hc ((max_lt_iff.mp hl).2) (hs.2 p ((max_lt_iff.mp hl).1) hd hh)

private def suspectSign (M d n : ℕ) := suspect M d n ∨ suspect M (-(d:ℤ)) n

private theorem sign_zero (M d : ℕ) : DensityZero (suspectSign M d) :=
  (suspect_zero M d).or (suspect_zero M (-(d:ℤ)))

private theorem suspect_signed {e : ℤ} {x y n M : ℕ}
    (he : e = 1 ∨ e = -1) (hs : ¬ IsSquare (e * x * y))
    (h : ∀ p : ℕ, [Fact p.Prime] → M < p → p ∣ n → ¬p^2 ∣ n → IsSquare ((e:ZMod p)*x*y)) :
    suspectSign M (x*y) n := by
  have hi : suspect M (e*x*y) n := by
    refine ⟨hs,?_⟩
    intro p _ hp hd hh
    simpa only [Int.cast_mul,Int.cast_natCast] using h p hp hd hh
  rcases he with rfl|rfl
  · exact Or.inl (by simpa only [one_mul,Nat.cast_mul] using hi)
  · exact Or.inr (by simpa only [neg_mul,one_mul,Nat.cast_mul] using hi)

/-- For fixed (x,v), the set of all degrees with such a record has density zero. -/
theorem xv_zero (x v : ℕ) :
    DensityZero fun k => ∃ a b u y, Grid k a b u y v x := by
  by_cases hv : 0 < v
  · apply (((sign_zero (x*(x+v)) (x*v)).affine v x hv).or
      (sign_zero x (x*(x+v)))).mono
    rintro k ⟨a,b,u,y,h⟩
    by_cases hB : IsSquare (signB b * (x:ℤ) * v)
    · exact Or.inr (suspect_signed (signed _) (h.fixed_xv hB) (h.xv_A))
    · exact Or.inl (suspect_signed (signed _) hB (h.xv_B))
  · apply zero_impossible
    rintro k ⟨a,b,u,y,h⟩
    exact hv h.pos.2.2.1

/-- For fixed (y,u), every record must have the triple form apart from
a density-zero set of degrees. -/
theorem yu_zero (y u : ℕ) :
    DensityZero fun k => ∃ a b v x, Grid k a b u y v x ∧ ¬ (k%4=3 ∧ Pythagorean k a) := by
  apply ((sign_zero (u+y) (u*y)).or (sign_zero (u+y) (y*(u+y)))).mono
  rintro k ⟨a,b,v,x,h,hn⟩
  by_cases hB : IsSquare (signB b * (u:ℤ) * y)
  · exact Or.inr (suspect_signed (signed _) (fun hA => hn (h.fixed_yu hB hA))
      (fun p _ hl hd hh => (h.yu_AB p hl hd hh).2))
  · exact Or.inl (suspect_signed (signed _) hB
      (fun p _ hl hd hh => (h.yu_AB p hl hd hh).1))

def fixedBad (M k : ℕ) : Prop :=
  ∃ a b u y v x, Grid k a b u y v x ∧
    ((x ≤ M ∧ v ≤ M) ∨ (y ≤ M ∧ u ≤ M)) ∧ ¬ (k%4=3 ∧ Pythagorean k a)

theorem fixed_zero (M : ℕ) : DensityZero (fixedBad M) := by
  have hx := zero_exists_le (fun x => zero_exists_le (xv_zero x) M) M
  have hy := zero_exists_le (fun y => zero_exists_le (yu_zero y) M) M
  apply (hx.or hy).mono
  rintro k ⟨a,b,u,y,v,x,h,⟨hx,hv⟩|⟨hy,hu⟩,hn⟩
  · exact Or.inl ⟨x,hx,v,hv,a,b,u,y,h⟩
  · exact Or.inr ⟨y,hy,u,hu,a,b,v,x,h,hn⟩

theorem fixed_density (M : ℕ) :
    Tendsto (fun X : ℕ => ((natSelected (fixedBad M) X).card:ℝ)/X) atTop (𝓝 0) :=
  fixed_zero M

/-- A formulation convenient when counting only the short positive gaps. -/
theorem fixed_non_three (M : ℕ) :
    DensityZero (fun k => k%4 ≠ 3 ∧ ∃ a b u y v x, Grid k a b u y v x ∧
      ((x ≤ M ∧ v ≤ M) ∨ (y ≤ M ∧ u ≤ M))) := by
  apply (fixed_zero M).mono
  rintro k ⟨hn,a,b,u,y,v,x,h,hb⟩
  exact ⟨a,b,u,y,v,x,h,hb,fun z => hn z.1⟩

end MooreDensity.DetBox
end
