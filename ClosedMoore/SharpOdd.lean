module

public import SharpOverlap

/-!
# Counting along odd closed walks
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

omit [Nonempty V] in
theorem five_count (a b c d e : Finset V) :
    a.card + b.card + c.card + d.card + e.card ≤
      2*Fintype.card V + (a∩b).card + (b∩c).card + (c∩d).card +
        (d∩e).card + (e∩a).card := by
  let v := fun (t : Finset V) (i : V) => if i ∈ t then 1 else 0
  have h (x y : Finset V) (i : V) : v x i + v y i ≤ 1 + v (x∩y) i := by
    by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp [v,hx,hy]
  have f (i : V) : v a i + v b i + v c i + v d i + v e i ≤
      2 + v (a∩b) i + v (b∩c) i + v (c∩d) i + v (d∩e) i + v (e∩a) i := by
    have := h a b i
    have := h b c i
    have := h c d i
    have := h d e i
    have := h e a i
    omega
  have ht := sum_le_sum (s := univ) (fun i _ => f i)
  simpa [sum_add_distrib,v,Nat.mul_comm,-mem_inter] using ht

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {s : ℝ}
variable (h : Setup G d s)
include h

variable (hn : 2*d^2 ≤ Fintype.card V ∨ 17 ≤ d)
include hn

theorem five {a b c x y : V} (p : G.Adj a b) (q : G.Adj b c)
    (r : G.Adj c x) (t : G.Adj x y) (w : G.Adj y a) : False := by
  have := five_count (ball G a) (ball G b) (ball G c) (ball G x) (ball G y)
  have := ball_size h a
  have := ball_size h b
  have := ball_size h c
  have := ball_size h x
  have := ball_size h y
  rcases hn with hn|hn
  · have := overlap_bound h p hn
    have := overlap_bound h q hn
    have := overlap_bound h r hn
    have := overlap_bound h t hn
    have := overlap_bound h w hn
    have hd : 10*d ≤ d^2+9 := by nlinarith only [h.degree]
    omega
  · have := overlap_further h p hn
    have := overlap_further h q hn
    have := overlap_further h r hn
    have := overlap_further h t hn
    have := overlap_further h w hn
    have := size_floor h
    have hd : 53*d ≤ 3*d^2+34 := by nlinarith only [hn]
    omega

end
end SharpMoore
