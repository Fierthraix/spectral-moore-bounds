module

public import WideScale
public import AnisoSum

/-!
# Residual geometry in the range y ≤ u

The three dyadic scales record the smaller class factor, the difference
of the class-factor exponents, and the quotient u/y. Outside the
anisotropic tails they force a bounded pair or comparable rows.
-/

@[expose] public section
namespace MooreDensity.DetBox.Wide

open Finset
open scoped Classical

variable {C : ℝ} {k a b u y v x i j d X M : ℕ} {f : Bool}

def residualBound (M : ℕ) := 2*(2^(M+1))^2

theorem residualBound_ge_two (M : ℕ) : 2 ≤ residualBound M :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem residualBound_pos (M : ℕ) : 1 ≤ residualBound M :=
  le_trans (by decide) (residualBound_ge_two M)

theorem exists_scale (G : Grid k a b u y v x) (hyu : y ≤ u) :
    ∃ f i j d, Scale f i j d u y v x := by
  obtain ⟨_,hy,_,hx⟩ := G.pos
  let f : Bool := decide (y ≤ x)
  have h₀ : 0 < sm f x y ∧ sm f x y ≤ bg f x y := by
    unfold sm bg f
    by_cases h : y ≤ x <;> simp [h] <;> omega
  let i := Nat.log 2 (sm f x y)
  let j := Nat.log 2 (bg f x y) - i
  let d := Nat.log 2 (u/y)
  have hj : i + j = Nat.log 2 (bg f x y) := by
    have h := Nat.log_mono_right (b:=2) h₀.2
    unfold j i
    omega
  have hr : 1 ≤ u/y := (Nat.le_div_iff_mul_le hy).mpr (by simpa)
  have h₁ : u < 2^(d+1)*y :=
    (Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_pow_succ_log_self (by decide : 1<2) _)
  refine ⟨f,i,j,d,Nat.pow_log_le_self _ h₀.1.ne',
    Nat.lt_pow_succ_log_self (by decide) _,?_,?_,?_,h₁,?_⟩
  · rw [hj]
    exact Nat.pow_log_le_self _ (h₀.1.trans_le h₀.2).ne'
  · rw [hj]
    exact Nat.lt_pow_succ_log_self (by decide) _
  · exact (Nat.le_div_iff_mul_le hy).mp (Nat.pow_log_le_self _ (by omega))
  · apply lt_of_mul_lt_mul_right _ (Nat.zero_le y)
    calc
      v*y < u*x := by rw [G.det]; omega
      _ < 2^(d+1)*y*x := Nat.mul_lt_mul_of_pos_right h₁ hx
      _ = _ := by ring

private theorem small_le (H : Scale f i j d u y v x) (hi : i ≤ M) :
    sm f x y ≤ 2^(M+1) :=
  H.small'.le.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem both_le (H : Scale f i j d u y v x) (hj : j ≤ M) :
    x ≤ 2^i * 2^(M+1) ∧ y ≤ 2^i * 2^(M+1) := by
  have hs := H.small'.le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i+1 ≤ i+(M+1)))
  have hb := H.large'.le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i+j+1 ≤ i+(M+1)))
  rw [pow_add] at hs hb
  cases f <;> simp only [sm,bg,Bool.false_eq_true,ite_true,ite_false] at hs hb <;> omega

private theorem other_le (H : Scale f i j d u y v x) (hd : d ≤ M) :
    u ≤ 2^(M+1)*y ∧ v ≤ 2^(M+1)*x := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d+1 ≤ M+1)
  exact ⟨H.ratio'.le.trans (Nat.mul_le_mul_right _ h),H.other.le.trans (Nat.mul_le_mul_right _ h)⟩

private theorem residual_cases (G : Grid k a b u y v x) (H : Scale f i j d u y v x)
    (hX : k ≤ X) (hyu : y ≤ u) (h : (i ≤ M ∧ min j d ≤ M) ∨ max j d ≤ M) :
    (x ≤ residualBound M ∧ y ≤ residualBound M) ∨
    (x ≤ residualBound M ∧ v ≤ residualBound M) ∨
    (y ≤ residualBound M ∧ u ≤ residualBound M) ∨
    (u+v ≤ residualBound M * X.sqrt ∧ y ≤ residualBound M*u ∧ x ≤ residualBound M*v) := by
  let A := 2^(M+1)
  have hA : 1 ≤ A := by unfold A; exact one_le_pow₀ (by decide)
  have h₂ : A*A ≤ residualBound M := by rw [residualBound,sq]; unfold A; omega
  have h₁ : A ≤ residualBound M := (Nat.le_mul_of_pos_right _ hA).trans h₂
  rcases h with ⟨hi,hmin⟩|hmax
  · rcases min_le_iff.mp hmin with hj|hd
    · obtain ⟨hx,hy⟩ := both_le H hj
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ M+1)
      have hb := (Nat.mul_le_mul_right A hh).trans h₂
      exact .inl ⟨hx.trans hb,hy.trans hb⟩
    · have hs := small_le H hi
      obtain ⟨hu,hv⟩ := other_le H hd
      have hb := (Nat.mul_le_mul_left A hs).trans h₂
      cases f
      · exact .inr (.inl ⟨hs.trans h₁,hv.trans hb⟩)
      · exact .inr (.inr (.inl ⟨hs.trans h₁,hu.trans hb⟩))
  · obtain ⟨hj,hd⟩ := max_le_iff.mp hmax
    obtain ⟨hx,hy⟩ := both_le H hj
    obtain ⟨hu,hv⟩ := other_le H hd
    have hi : 2^i ≤ X.sqrt := by
      apply Nat.le_sqrt'.mpr
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show i*2 ≤ 2*i+j+d by omega)).trans ((H.limits G).1.trans hX)
    have hs : u+v ≤ residualBound M * X.sqrt := by
      calc
        _ ≤ A*(2^i*A) + A*(2^i*A) :=
          Nat.add_le_add (hu.trans (Nat.mul_le_mul_left A hy))
            (hv.trans (Nat.mul_le_mul_left A hx))
        _ = residualBound M * 2^i := by unfold residualBound A; ring
        _ ≤ _ := Nat.mul_le_mul_left _ hi
    have hy' := hyu.trans (Nat.le_mul_of_pos_left u (residualBound_pos M))
    have hx' : x ≤ 2*v := by
      apply Nat.le_of_mul_le_mul_left _ G.pos.1
      rw [G.det]
      have he := Nat.mul_le_mul_left v hyu
      have hvu := Nat.mul_pos G.pos.2.2.1 G.pos.1
      rw [show u*(2*v) = 2*(v*u) by ring]
      omega
    exact .inr (.inr (.inr ⟨hs,hy',hx'.trans
      (Nat.mul_le_mul_right _ (residualBound_ge_two M))⟩))

theorem wide_residual (G : Grid k a b u y v x) (M : ℕ)
    (hX : k ≤ X) (hyu : y ≤ u) (ho : ordinary C k) :
    k ∈ anisoTail (degrees C false) X M ∨
    k ∈ anisoTail (degrees C true) X M ∨
    (x ≤ residualBound M ∧ y ≤ residualBound M) ∨
    (x ≤ residualBound M ∧ v ≤ residualBound M) ∨
    (y ≤ residualBound M ∧ u ≤ residualBound M) ∨
    (u+v ≤ residualBound M * X.sqrt ∧ y ≤ residualBound M*u ∧ x ≤ residualBound M*v) := by
  obtain ⟨f,i,j,d,H⟩ := exists_scale G hyu
  by_cases h : (i ≤ M ∧ min j d ≤ M) ∨ max j d ≤ M
  · exact .inr (.inr (residual_cases G H hX hyu h))
  obtain ⟨hl,hh⟩ := H.limits G
  have hk : 1 ≤ k := (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans hl
  have ht : k ∈ anisoTail (degrees C f) X M := by
    refine mem_anisoTail.mpr ⟨mem_Icc.mpr ⟨hk,hX⟩,i,j,d,
      Nat.le_log_of_pow_le (by decide) (hl.trans hX),h,?_⟩
    exact mem_filter.mpr ⟨mem_range.mpr hh,ho,a,b,u,y,v,x,G,H⟩
  cases f
  · exact .inl ht
  · exact .inr (.inl ht)

end MooreDensity.DetBox.Wide
