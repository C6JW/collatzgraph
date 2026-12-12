import Collatz.Defs
import Collatz.D.CarryLessGeneral

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- Carry-less "7n+1" (`CLG 7`, multiplier `x^2+x+1`) has infinitely many periodic points whose
parity sequence is not doubled at any phase: above every bound `B` there is a periodic point
`n > B` (`(CLG 7)^[p] n = n`, `p > 0`) such that for every shift `j` some pair of consecutive
letters `(j+2i, j+2i+1)` of its parity sequence differ. Such cycles cannot come from the
doubling map of `S0125`. -/
def S0230 : Prop :=
  ∀ B : ℕ, ∃ n p : ℕ, B < n ∧ 0 < p ∧ (CLG 7)^[p] n = n ∧
    ∀ j : ℕ, ∃ i : ℕ, (CLG 7)^[j + 2 * i] n % 2 ≠ (CLG 7)^[j + 2 * i + 1] n % 2

end Collatz.S
