module

public import Triple
public import Rectangle

/-!
# Mean of a periodic square-weight summand in three dimensions
-/

@[expose] public section
namespace MooreDensity
noncomputable section


open Finset

def cubeMean (d : ℕ) (F : ℕ → ℕ → ℕ → ℝ) :=
  avg d (fun u => avg d (fun v => avg d (F u v)))

lemma cube_upper {d : ℕ} (hd : 0 < d) (F : ℕ → ℕ → ℕ → ℝ)
    (hp : ∀ u v, Period d (F u v)) (hb : ∀ u v w, |F u v w| ≤ 1)
    (hi : ∀ u v u' v', u ≡ u' [MOD d] → v ≡ v' [MOD d] →
      avg d (F u v) = avg d (F u' v')) (U V W : ℕ) :
    (∑ u ∈ range U, ∑ v ∈ range V, ∑ w ∈ range W, F u v w) ≤
      (U:ℝ)*V*W*cubeMean d F + 2*d*((U:ℝ)*V+U*W+V*W) := by
  let G (u v : ℕ) := avg d (F u v)
  let L (u : ℕ) := avg d (G u)
  have h₁ (u : ℕ) : Period d (G u) := fun a b h => hi u a u b (Nat.ModEq.refl _) h
  have h₂ : Period d L := by
    intro u u' hu
    have he : G u = G u' := funext fun v => hi u v u' v hu (Nat.ModEq.refl _)
    simp only [L,he]
  have h₃ (u v : ℕ) : |G u v| ≤ 1 := bounded_avg hd (hb u v)
  have h₄ (u : ℕ) : |L u| ≤ 1 := bounded_avg hd (h₃ u)
  calc
    _ ≤ ∑ u ∈ range U, ∑ v ∈ range V, ((W:ℝ)*G u v + 2*d) :=
      sum_le_sum fun u _ => sum_le_sum fun v _ => periodic_upper hd (hp u v) (hb u v) W
    _ = ∑ u ∈ range U, ((W:ℝ)*(∑ v ∈ range V, G u v) + V*(2*(d:ℝ))) := by
      simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_range]
      ring
    _ ≤ ∑ u ∈ range U, ((W:ℝ)*((V:ℝ)*L u+2*d) + V*(2*(d:ℝ))) :=
      sum_le_sum fun u _ => add_le_add_left
        (mul_le_mul_of_nonneg_left (periodic_upper hd (h₁ u) (h₃ u) V) (by positivity)) _
    _ = (W:ℝ)*(V*(∑ u ∈ range U, L u)+U*(2*(d:ℝ))) + U*(V*(2*(d:ℝ))) := by
      simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_range]
      ring
    _ ≤ (W:ℝ)*(V*((U:ℝ)*avg d L+2*d)+U*(2*(d:ℝ))) + U*(V*(2*(d:ℝ))) := by
      gcongr
      exact periodic_upper hd h₂ h₄ U
    _ = _ := by change _ = (U:ℝ)*V*W*avg d L+_; ring

variable {P : Finset ℕ} {D : ℕ} {g : ℕ → ℝ} {B : ℕ → ℕ → ℕ → ℕ → ℝ}

theorem Triple.single (h : Triple P g B) {i : PairIndex} (hi : i ∈ pairs P D)
    (U V W : ℕ) :
    (∑ u ∈ range U, ∑ v ∈ range V, ∑ w ∈ range W, term g (B u) i v w) ≤
      (U:ℝ)*V*W*termMean g i + 2*(D:ℝ)^4*((U:ℝ)*V+U*W+V*W) := by
  let F u v w := term g (B u) i v w
  let d := per 2 i
  obtain ⟨hd,hle⟩ := per_range h.prime hi 2
  have hp (u v : ℕ) : Period d (F u v) := by
    intro w w' hw
    exact term_per v w v w' fun p hp => h.last p (support_sub hi hp) _ _ _ _
      (hw.of_dvd (dvd_prod_of_mem (fun q : ℕ => q^2) hp))
  have hb (u v w : ℕ) : |F u v w| ≤ 1 :=
    term_bound hi h.bound (fun p hp => h.bit p hp u) v w
  obtain ⟨hi₁,hi₂⟩ := h.moment i.1 i.2 (support_sub hi)
  have hin (u v u' v' : ℕ) (hu : u ≡ u' [MOD d]) (hv : v ≡ v' [MOD d]) :
      avg d (F u v) = avg d (F u' v') :=
    congrArg (fun z : ℝ => z/d) (hi₁ u v u' v' hu hv)
  have hm : cubeMean d F = termMean g i := by
    have hh : (∑ u ∈ range d, ∑ v ∈ range d, ∑ w ∈ range d, F u v w) =
        (d:ℝ)^3*termMean g i := hi₂
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    simp only [cubeMean,avg,div_eq_mul_inv,← sum_mul,hh]
    field_simp
  have H := cube_upper hd F hp hb hin U V W
  rw [hm] at H
  apply H.trans
  have hle' : (d:ℝ) ≤ (D:ℝ)^4 := by exact_mod_cast hle
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle' (by norm_num)) (by positivity)) _

end
end MooreDensity

