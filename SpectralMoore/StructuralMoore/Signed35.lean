module

public import SignedTable
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# A five-prime signed certificate at exponent 35

The sole possible nontrivial support corresponds to 11 * 43 * 86171.
The complementary class size is 3 * 281 = 843. The quotient obstruction
at the prime 6793147 applies at this class size.
-/

@[expose] public section
namespace MooreArithmetic
open Matrix

private def labels35 : Fin 5 → ℕ := ![3, 11, 43, 281, 86171]

private def adjacency35 : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  !![0,1,0,1,1;
     0,0,1,1,1;
     1,0,0,0,1;
     1,1,0,0,1;
     0,0,0,1,0]

private def rows35 : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  !![1,0,0,1,0;
     0,0,0,0,0;
     1,1,0,0,0;
     1,1,1,1,0;
     0,1,1,1,0]

theorem signed35 : Squarefree 34359738369 ∧ SignedCertificate 34359738369 40758883 := by
  apply signed_table labels35 1 adjacency35 rows35 ![1,1,1,0,1] ![0,1,1,0,1]
  · intro i
    fin_cases i <;> norm_num [labels35]
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · decide
  · decide
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [adjacency35, labels35]
  · intro i
    fin_cases i <;> norm_num [minusBit, labels35]
  · decide
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> decide

theorem quotient35 :
    Nat.Prime 6793147 ∧ 34359738369 - 843 = 6793147 ^ (2 * 0 + 1) * 5058 ∧
      ¬ 6793147 ∣ (5058 : ℕ) ∧ ¬ IsSquare (843 : ZMod 6793147) := by
  refine ⟨by norm_num, by decide, by decide, ?_⟩
  simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one
    (show jacobiSym 843 6793147 = -1 by norm_num)

end MooreArithmetic
