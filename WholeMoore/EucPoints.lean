module

public import EucMean

/-!
# Sieve for an arbitrary row transformation
-/

@[expose] public section
namespace MooreDensity.DetBox.Euclid
noncomputable section


open Finset
open scoped Classical

def bad (l : Path) (f : Bool) (e n : ℤ) := badIndicator l f e n (seedA f) (seedB f)

lemma bad_triple (l : Path) (f : Bool) (m : ℕ) {e n : ℤ} (he : e=1 ∨ e= -1) (hn : n=1 ∨ n= -1) :
    Triple (smallP m) logDensity (bad l f e n) := by
  have H (p : ℕ) (hp : p ∈ smallP m) := (small_mem.mp hp).2
  refine ⟨fun p hp => (H p hp).1,?_,?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨h₀,h₁,_⟩ := logDensity_bounds p (H p hp).2
    exact ⟨h₀.le,h₁⟩
  · exact fun p hp r s t => bad_bit l f _ _ _ _ r s t p (H p hp).1
  · exact fun p hp r s t t' => bad_period l f _ _ _ _ r s t t' p (H p hp).1
  · exact fun p hp r s r' s' => bad_invariant l f _ _ _ _ r s r' s' p (H p hp).1
  · intro p hp
    have := (H p hp).2
    exact bad_mean l f e n (seedA f) (seedB f) p (H p hp).1 (by omega) he hn


def degree (u y _v x : ℕ) := x*(u+y)

theorem pull_degree (l : Path) (k u y v x : ℕ) (e n : ℤ)
    (hg : pull (works e n k) l u y v x) : pull degree l u y v x = k := by
  induction l generalizing u y v x with
  | nil =>
    rw [pull_nil] at hg ⊢
    obtain ⟨a,b,h,-⟩ := hg
    exact h.degree.symm
  | cons head l ih =>
    rcases head with ⟨_|_,t⟩ <;> (first | rw [pull_left] at hg ⊢ | rw [pull_right] at hg ⊢) <;> exact ih _ _ _ _ hg

def read (l : Path) (f : Bool) (w : ℕ × ℕ × ℕ) : ℕ :=
  let r := w.1
  let s := w.2.1
  let t := w.2.2
  let R := (seedA f r s + (t:ℤ)*r).toNat
  let S := (seedB f r s + (t:ℤ)*s).toNat
  if f then pull degree l R S r s else pull degree l r s R S

def points (l : Path) (f : Bool) (m U V W : ℕ) (e n : ℤ) : Finset (ℕ × ℕ × ℕ) :=
  (range U ×ˢ range V ×ˢ range W).filter
    (fun w => ∀ p ∈ smallP m, bad l f e n w.1 w.2.1 w.2.2 p = 0)

theorem records (l : Path) (f : Bool) (m U V W : ℕ) {e n : ℤ} {k u y v x : ℕ}
    (h : pull (works e n k) l u y v x)
    (hu : 0 < u) (hy : 0 < y) (hv : 0 < v) (hx : 0 < x) (hd : u*x=v*y+1)
    (hr : (if f then v else u) < U)
    (hs : (if f then x else y) < V)
    (ht : (if f then u else v)/(if f then v else u) < W) :
    k ∈ (points l f m U V W e n).image (read l f) := by
  let r := if f then v else u
  let s := if f then x else y
  let t := (if f then u else v)/r
  have H := row_coordinates f u y v x hu hy hv hx hd
  rw [mem_image]
  refine ⟨(r,s,t),?_,?_⟩
  · rw [points,mem_filter]
    refine ⟨mem_product.mpr ⟨mem_range.mpr hr,mem_product.mpr
      ⟨mem_range.mpr hs,mem_range.mpr ht⟩⟩,?_⟩
    intro p hp
    have hp' := (small_mem.mp hp).2.1
    let : Fact p.Prime := ⟨hp'⟩
    exact bad_zero l f _ _ _ _ r s t p hp' u y v x hd H (pulled l e n p h)
  · have he := pull_degree l k u y v x e n h
    cases f <;> simp only [r,s,t,Bool.false_eq_true,↓reduceIte,read] at H ⊢ <;>
      obtain ⟨_,_,h₁,h₂⟩ := H <;> rw [h₁,h₂,Int.toNat_natCast,Int.toNat_natCast,he]

end
end MooreDensity.DetBox.Euclid

