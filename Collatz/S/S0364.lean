import Collatz.Defs
import Collatz.D.CarryLessGeneral
import Mathlib.Data.Finset.Card

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- Exponentially many carry-less 7n+1 periodic points at dyadic periods: for every `j ≥ 2`,
with `P = 2^(j+1)`, at least `2^(P/4) = 2^(2^j / 2)` positive numbers `n < 2^(2P)` satisfy
`(CLG 7)^[P] n = n`. -/
def S0364 : Prop :=
  ∀ j : ℕ, 2 ≤ j →
    2 ^ (2 ^ j / 2) ≤
      ((Finset.range (2 ^ (2 ^ (j + 2)))).filter
        (fun n => 0 < n ∧ (CLG 7)^[2 ^ (j + 1)] n = n)).card

end Collatz.S
