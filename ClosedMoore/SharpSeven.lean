module

public import SharpOdd

/-!
# Excluding seven-step closed walks
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

omit [Nonempty V] in
theorem seven_count (a b c d e f g : Finset V)
    (ab : Disjoint a b) (bc : Disjoint b c) (cd : Disjoint c d) (de : Disjoint d e)
    (ef : Disjoint e f) (fg : Disjoint f g) (ga : Disjoint g a) :
    a.card+b.card+c.card+d.card+e.card+f.card+g.card ≤ 3*Fintype.card V := by
  let v := fun (t : Finset V) (i : V) => if i ∈ t then 1 else 0
  have h {x y : Finset V} (p : Disjoint x y) (i : V) : v x i + v y i ≤ 1 := by
    by_cases hx : i ∈ x
    · simp [v,hx,disjoint_left.mp p hx]
    · by_cases hy : i ∈ y <;> simp [v,hx,hy]
  have ht (i : V) : v a i+v b i+v c i+v d i+v e i+v f i+v g i ≤ 3 := by
    have := h ab i
    have := h bc i
    have := h cd i
    have := h de i
    have := h ef i
    have := h fg i
    have := h ga i
    omega
  have he := sum_le_sum (s := univ) (fun i _ => ht i)
  simpa [v,sum_add_distrib,Nat.mul_comm] using he

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {s : ℝ}
variable (h : Setup G d s)
include h

variable (hn : 2*d^2 ≤ Fintype.card V ∨ 17 ≤ d)
include hn

omit h hn [Nonempty V] in
theorem shell_path {i x : V} (hx : x ∈ shell G i) : ∃ a, G.Adj i a ∧ G.Adj a x := by
  rw [mem_shell,R] at hx
  split at hx
  · contradiction
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (common G i x).card by omega)
  simp [common] at ha
  exact ⟨a,ha.1,ha.2.symm⟩

omit h hn [Nonempty V] in
theorem ball_path {i j x : V} (p : G.Adj i j) (hx : x ∈ ball G i) :
    ∃ a, G.Adj i a ∧ G.Adj a x := by
  rcases mem_insert.mp hx with rfl | e
  · exact ⟨j,p,p.symm⟩
  · exact shell_path e

theorem separated {i j : V} (p : G.Adj i j) : Disjoint (ball G i) (ball G j) := by
  rw [Finset.disjoint_left]
  intro x hi hj
  obtain ⟨a,q,r⟩ := ball_path p hi
  obtain ⟨b,t,u⟩ := ball_path p.symm hj
  exact five h hn p t u r.symm q.symm

theorem seven {a b c x y z w : V} (p : G.Adj a b) (q : G.Adj b c) (r : G.Adj c x)
    (t : G.Adj x y) (e : G.Adj y z) (f : G.Adj z w) (g : G.Adj w a) : False := by
  have := seven_count _ _ _ _ _ _ _ (separated h hn p) (separated h hn q)
    (separated h hn r) (separated h hn t) (separated h hn e) (separated h hn f)
    (separated h hn g)
  have := ball_size h a
  have := ball_size h b
  have := ball_size h c
  have := ball_size h x
  have := ball_size h y
  have := ball_size h z
  have := ball_size h w
  rcases hn with hn|hn
  · have := overlap_bound h p hn
    have hd : 10*d ≤ d^2+9 := by nlinarith only [h.degree]
    omega
  · have := overlap_further h p hn
    have := size_floor h
    have hd : 11*d ≤ d^2 := by nlinarith only [hn]
    omega

end
end SharpMoore
