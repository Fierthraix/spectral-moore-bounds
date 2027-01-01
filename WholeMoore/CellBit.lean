module

public import OddWeights

/-! Indicator of excluded cells, its period and its two-coordinate mean. -/

@[expose] public section
namespace MooreDensity
open Finset
noncomputable section

def cellBit (sg : Bool) (u v p : ℕ) : ℝ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    if ((u:ZMod (p^2)), (v:ZMod (p^2))) ∈ oddCells p (if sg then 1 else -1) then 1 else 0
  else 0

theorem cellBit_bit (sg : Bool) (p : ℕ) (h : p.Prime) (u v : ℕ) :
    cellBit sg u v p = 0 ∨ cellBit sg u v p = 1 := by
  rw [cellBit, dite_eq_left h]
  split_ifs <;> simp

theorem cellBit_period (sg : Bool) (p : ℕ) (h : p.Prime) (u v u' v' : ℕ)
    (hu : u ≡ u' [MOD p^2]) (hv : v ≡ v' [MOD p^2]) :
    cellBit sg u v p = cellBit sg u' v' p := by
  simp only [cellBit, dite_eq_left h, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu,
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hv]

private theorem sum_cast (n : ℕ) [NeZero n] (f : ZMod n → ℝ) :
    (∑ i ∈ range n, f i) = ∑ a : ZMod n, f a := by
  apply sum_bij' (fun (i : ℕ) _ => (i : ZMod n)) (fun a _ => a.val)
  · exact fun _ _ => mem_univ _
  · exact fun a _ => mem_range.mpr a.val_lt
  · exact fun i hi => (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt (mem_range.mp hi))
  · intro a _
    simp
  · intro _ _
    rfl

private theorem sum_indicator (n : ℕ) [NeZero n] (S : Finset (ZMod n × ZMod n)) :
    (∑ u ∈ range n, ∑ v ∈ range n,
      if ((u:ZMod n),(v:ZMod n)) ∈ S then (1:ℝ) else 0) = (S.card:ℝ) := by
  let f : ZMod n × ZMod n → ℝ := fun x => if x ∈ S then 1 else 0
  have h : (∑ x, f x) = (S.card:ℝ) := by
    rw [show f = (fun x => if x ∈ S then 1 else 0) by rfl, sum_boole, filter_mem_eq_inter,
      univ_inter]
  rw [← h,Fintype.sum_prod_type]
  rw [← sum_cast n (fun a => ∑ b, f (a,b))]
  exact sum_congr rfl (fun u _ => sum_cast n (fun b => f (u,b)))

theorem cellBit_mean (sg : Bool) (p : ℕ) (h : p.Prime) (hp : 5 ≤ p) :
    (∑ u ∈ range (p^2), ∑ v ∈ range (p^2), cellBit sg u v p) =
      (↑(p^2:ℕ):ℝ)^2 * oddDensity p := by
  let : Fact p.Prime := ⟨h⟩
  have hs : (if sg then (1:ZMod p) else -1) ≠ 0 := by split <;> simp
  simp only [cellBit,dite_eq_left h]
  rw [sum_indicator,oddDensity_eq p hp _ hs,Nat.cast_pow]
  have hpos : 0 < (p:ℝ) := by exact_mod_cast h.pos
  field_simp

end
end MooreDensity

