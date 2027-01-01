module

public import EucPoints

/-!
# Arbitrarily small proportion on sufficiently long transformed boxes
-/

@[expose] public section
namespace MooreDensity.DetBox.Euclid
noncomputable section


open Finset
open scoped Classical

theorem sparse_points {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ (l : Path) (f : Bool) (U V W : ℕ) (e n : ℤ),
    (e=1 ∨ e= -1) → (n=1 ∨ n= -1) → 2^m ≤ U → 2^m ≤ V → 2^m ≤ W →
    ((points l f m U V W e n).card:ℝ) ≤ (U:ℝ)*V*W*δ := by
  obtain ⟨C,hC,h⟩ := log_numerics
  obtain ⟨m,hm⟩ := exists_nat_gt (C/δ)
  have hm' : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have hmp : 0 < m := by exact_mod_cast hm'
  refine ⟨m,hmp,?_⟩
  intro l f U V W e n he hn hu hv hw
  have h1 : 1 ≤ level m := Nat.one_le_pow _ _ (by decide)
  apply le_trans ((bad_triple l f m he hn).bound_sift h1 (by positivity) hu hv hw _ ?_)
  · rw [Nat.cast_pow,Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (h m)
    rw [div_le_iff₀ (by positivity)]
    have ht : (m:ℝ) ≤ (1+(m:ℝ))^(3/2:ℝ) :=
      le_trans (by simp : (m:ℝ) ≤ 1+m) (Real.self_le_rpow_of_one_le (by linarith) (by norm_num))
    have hk := (div_lt_iff₀ hd).mp hm
    nlinarith
  · intro w hw
    rw [points,mem_filter,mem_product,mem_product,mem_range,mem_range,mem_range] at hw
    exact ⟨hw.1.1,hw.1.2.1,hw.1.2.2,hw.2⟩

end
end MooreDensity.DetBox.Euclid

