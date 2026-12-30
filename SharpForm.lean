module

public import MooreGap
public import Mathlib.Algebra.Order.Star.Real

/-!
# Positive spectral form at the square-root cutoff
-/

@[expose] public section
namespace SharpMoore
noncomputable section
open Matrix Finset SimpleGraph MooreGap

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

structure Setup (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (s : ℝ) : Prop where
  reg : G.IsRegularOfDegree d
  upper : SecondAtMost (G.adjMatrix ℝ) s
  large : 2*(d:ℝ)*((d:ℝ)-1) < Fintype.card V
  degree : 9 ≤ d
  root : s^2 = d
  pos : 0 < s

def form (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (s : ℝ) :=
  s • (1 : Matrix V V ℝ) - shift (G.adjMatrix ℝ) d s

def pair (M : Matrix V V ℝ) (x y : V → ℝ) := x ⬝ᵥ M *ᵥ y

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {s : ℝ}
variable (h : Setup G d s)
include h

theorem psd : (form G d s).PosSemidef := by
  have ha := reg_graph G h.reg
  have hm : (form G d s).IsHermitian :=
    (isHermitian_one.smul (show IsSelfAdjoint s from star_trivial s)).sub (shift_symm ha s)
  rw [hm.posSemidef_iff_eigenvalues_nonneg]
  intro j
  let v := vec hm j
  let x := hm.eigenvalues j
  have e : form G d s *ᵥ v = x • v := hm.mulVec_eigenvectorBasis j
  rw [form,sub_mulVec,smul_mulVec,one_mulVec] at e
  have ev : shift (G.adjMatrix ℝ) d s *ᵥ v = (s-x) • v := by
    rw [sub_smul,← e,sub_sub_cancel]
  obtain ⟨f,g⟩ := principal ha ev
  change 0 ≤ x
  rcases mul_eq_mul_right_iff.mp g with he | he
  · linarith
  · have hh := h.upper v (s-x) (vec_ne_zero hm j) he (by
      simpa [he,show (fun _ : V => (0:ℝ)) = 0 from rfl] using f)
    linarith

theorem pair_symm (x y : V → ℝ) :
    pair (form G d s) x y = pair (form G d s) y x := by
  have e := isHermitian_iff_isSymm.mp (psd h).isHermitian
  rw [pair,pair,dotProduct_mulVec,← mulVec_transpose,e,dotProduct_comm]

theorem positive (x : V → ℝ) : 0 ≤ pair (form G d s) x x := by
  simpa [pair] using (psd h).dotProduct_mulVec_nonneg x

theorem null (x : V → ℝ) (e : pair (form G d s) x x = 0) :
    form G d s *ᵥ x = 0 := by
  exact (psd h).dotProduct_mulVec_zero_iff.mp (by simpa [pair] using e)

theorem cs (x y : V → ℝ) :
    pair (form G d s) x y ^ 2 ≤
      pair (form G d s) x x * pair (form G d s) y y := by
  let M := form G d s
  have hxy : pair M y x = pair M x y := pair_symm h y x
  rcases (positive h x).eq_or_lt with hx | hx
  · have e := null h x hx.symm
    rw [← pair_symm h y x,← hx]
    simp [pair,e]
  have hn := positive h ((pair M x x) • y - (pair M x y) • x)
  change 0 ≤ pair M _ _ at hn
  have ht : 0 ≤ pair M x x * (pair M x x * pair M y y - pair M x y ^ 2) := by
    unfold pair at hn hxy ⊢
    simp only [mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,
      smul_dotProduct,dotProduct_smul,smul_eq_mul,hxy] at hn
    linarith only [hn]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ht hx)

omit h [Nonempty V] [DecidableEq V] in
theorem expand (M : Matrix V V ℝ) (x y z : V → ℝ) :
    pair M (x+y) z = pair M x z + pair M y z := by
  simp [pair,add_dotProduct]

omit h [Nonempty V] [DecidableEq V] in
theorem expand_r (M : Matrix V V ℝ) (x y z : V → ℝ) :
    pair M x (y+z) = pair M x y + pair M x z := by
  simp [pair,mulVec_add,dotProduct_add]

end
end SharpMoore
