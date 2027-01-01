module

public import Numerics
public import PlusWeights

/-!
# The uniform two-variable sieve estimate
-/

@[expose] public section
namespace MooreDensity.Plus
noncomputable section


open Finset
open scoped Classical

lemma each_cost (flip sg : Bool) (i j t : ℕ) :
    ((sifted flip sg i j t).card : ℝ) ≤ cost (2^(i+1)) (2^(j+1)) (level i) (level j)
      (weightMass (smallP i) oddDensity (level i))
      (weightMass (largeP i j) (fun p => 1/(p:ℝ)) (level j)) := by
  refine rectangle_bound _ _ _ (first_sieve i flip sg) (second_sieve i j t) ?_ ?_ ?_ ?_
  · exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  · exact Nat.one_le_pow _ _ (by decide)
  · exact Nat.one_le_pow _ _ (by decide)
  · intro w hw
    rw [sifted,mem_filter,plusBoxPairs,mem_filter,mem_product,mem_Ico,mem_Ico] at hw
    exact ⟨hw.1.1.1.2,hw.1.1.2.2,hw.2⟩

theorem uniform_box : plusRectangleBound := by
  obtain ⟨C,hC,I,hI,H⟩ := numerics
  refine ⟨8002*C,by positivity,I,?_⟩
  intro flip i j hi hij
  let s (a : Bool × ℕ) := sifted flip a.1 i j a.2
  have h1 := (card_le_card (sifted_cover flip (hI.trans hi) hij)).trans
    (card_biUnion_le (s := choices) (t := s))
  let L := C * (2:ℝ)^(i+j) / ((i:ℝ)^(3/2:ℝ)*j)
  have h2 (a : Bool × ℕ) : ((s a).card : ℝ) ≤ L :=
    (each_cost flip a.1 i j a.2).trans (H i j hi hij)
  have hc : choices.card = 8002 := by
    rw [choices,card_product,card_range,card_univ,Fintype.card_bool]
  calc
    _ ≤ ((∑ a ∈ choices, (s a).card : ℕ) : ℝ) := Nat.cast_le.mpr h1
    _ ≤ ∑ _a ∈ choices, L := by rw [Nat.cast_sum]; exact sum_le_sum fun a _ => h2 a
    _ = _ := by rw [sum_const, nsmul_eq_mul,hc]; unfold L; push_cast; ring

end
end MooreDensity.Plus

