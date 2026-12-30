module

public import FastCoverage
public import FastRows
public import Maxima
/-!
# A kernel-checkable certificate for an entire spectral Moore maximum
-/

@[expose] public section
namespace MooreArithmetic.Archive
noncomputable section
open Matrix SharpMoore SharpMoore.General



/-- The decimal fields from the right are the rule, two exponents, a
six-digit modulus, and a class size. No packing invariant is assumed in
the proof. Arithmetic hypotheses and coverage are checked after decoding. -/
def unpack (k w : ℕ) : FastRows.R :=
  let a := w / 1000000000
  let p := (w / 1000) % 1000000
  let i := (w / 100) % 10
  let j := (w / 10) % 10
  let t := w % 10
  let b := k*(k-1)/a+1
  let main := decide ( t = 2 ∨ t = 3 ∨ t = 6 ∨ t = 7)
  let x := (if main then k else k-a)/p^(2*i+1)
  let y := a/p^(2*j+(t+1)%2)
  let h := if main then (k*(k-1)+a+b)/2 else (b+1)/2
  let rule : FastRows.Rule := match t with
    | 0 => .quotient | 1 => .incidence | 2 => .direct | 3 => .projected
    | 4 => .reducedA | 5 => .reducedB | 6 => .incOdd | 7 => .incEven
    | 8 => .quotOdd | _ => .quotEven
  ⟨k,a,rule,p,x,y,i,j,h⟩

structure Certificate where
  k : ℕ
  q : ℕ
  e : ℕ
  factors : List (ℕ × ℕ)
  codes : List ℕ

def Certificate.rows (c : Certificate) : List FastRows.R := c.codes.map (unpack c.k)

def valid (c : Certificate) : Bool :=
  decide (17 ≤ c.k) &&
    FastCoverage.check c.k c.q c.e c.factors (c.rows.map FastRows.R.a) &&
    c.rows.all (fun w => w.k == c.k && FastRows.check w)

theorem valid_sound {c : Certificate} (h : valid c = true) : 17 ≤ c.k ∧ Plateau c.k := by
  simp only [valid, Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hk,hc⟩,hr⟩ := h
  obtain ⟨hpp,hcover⟩ := FastCoverage.sound _ _ _ _ _ hc
  refine ⟨hk,unit_plateau hk hpp ?_⟩
  intro a ha hu hd E
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (hcover a ha hu hd)
  obtain ⟨he,hv⟩ := hr w hw
  apply FastRows.exclude hv
  rw [he]
  exact E

def Verified (ks : List ℕ) : Prop := ∀ k ∈ ks, 17 ≤ k ∧ Plateau k

theorem Verified.append {xs ys : List ℕ} (hx : Verified xs) (hy : Verified ys) :
    Verified (xs ++ ys) := by
  intro k hk
  exact (List.mem_append.mp hk).elim (hx k) (hy k)

def validBatch (ks : List ℕ) (cs : List Certificate) : Bool :=
  (cs.map Certificate.k == ks) && cs.all valid

theorem verify_batch {ks : List ℕ} (cs : List Certificate)
    (h : validBatch ks cs = true) : Verified ks := by
  simp only [validBatch,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨rfl,h⟩ := h
  intro k hk
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hk
  exact valid_sound (h c hc)

structure Segment (l u n : ℕ) (xs : List ℕ) : Prop where
  size : xs.length = n
  unique : xs.Nodup
  inside : ∀ x ∈ xs, l ≤ x ∧ x < u
  sound : Verified xs

theorem segment {l u n : ℕ} {xs : List ℕ} (cs : List Certificate)
    (h : validBatch xs cs = true)
    (hd : xs.length = n ∧ List.IsChain (· < ·) xs ∧ ∀ x ∈ xs, l ≤ x ∧ x < u) :
    Segment l u n xs :=
  ⟨hd.1,(List.isChain_iff_pairwise.mp hd.2.1).nodup,hd.2.2,verify_batch cs h⟩

theorem Segment.join {l m u n n' : ℕ} {xs ys : List ℕ}
    (a : Segment l m n xs) (b : Segment m u n' ys) (hl : l ≤ m) (hu : m ≤ u) :
    Segment l u (n+n') (xs ++ ys) := by
  refine ⟨by rw [List.length_append,a.size,b.size],List.nodup_append.mpr
    ⟨a.unique,b.unique,?_⟩,?_,a.sound.append b.sound⟩
  · intro x hx y hy
    exact ne_of_lt ((a.inside x hx).2.trans_le (b.inside y hy).1)
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨h₁,h₂⟩ := a.inside x h
      exact ⟨h₁,h₂.trans_le hu⟩
    · obtain ⟨h₁,h₂⟩ := b.inside x h
      exact ⟨hl.trans h₁,h₂⟩

end
end MooreArithmetic.Archive

