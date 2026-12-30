module

public import Coverage
public import AllRows
public import Maxima
/-!
# A kernel-checkable certificate for an entire spectral Moore maximum
-/

@[expose] public section
namespace MooreArithmetic
noncomputable section
open Matrix SharpMoore SharpMoore.General


structure Certificate where
  k : ℕ
  q : ℕ
  e : ℕ
  factors : List (ℕ × ℕ)
  rows : List AllRows.R

def valid (c : Certificate) : Bool :=
  decide (17 ≤ c.k) &&
    Coverage.check c.k c.q c.e c.factors (c.rows.map AllRows.R.a) &&
    c.rows.all (fun w => w.k == c.k && AllRows.check w)

theorem valid_sound {c : Certificate} (h : valid c = true) : 17 ≤ c.k ∧ Plateau c.k := by
  simp only [valid, Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
  obtain ⟨⟨hk,hc⟩,hr⟩ := h
  obtain ⟨hpp,hcover⟩ := Coverage.sound _ _ _ _ _ hc
  refine ⟨hk,unit_plateau hk hpp ?_⟩
  intro a ha hu hd E
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (hcover a ha hu hd)
  obtain ⟨he,hv⟩ := hr w hw
  apply AllRows.exclude hv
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

end
end MooreArithmetic

