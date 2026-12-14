import Collatz.Defs
import Collatz.D.CarryLessFamily
import Mathlib.Data.Finset.Card

namespace Collatz.S

open Collatz.D.CarryLessFamily

/-- Carry-less 5n+1 realises unboundedly many odd parts of cycle lengths: for every `U` there
is a `CL5` cycle (point `n > 0` of minimal period `p > 0`) whose number of odd iterates per
period is `2^j · u` with `u` odd and `u > U`. -/
def S0367 : Prop :=
  ∀ U : ℕ, ∃ n p j u : ℕ, 0 < n ∧ 0 < p ∧ CL5^[p] n = n ∧
    (∀ q : ℕ, 0 < q → q < p → CL5^[q] n ≠ n) ∧
    ((Finset.range p).filter (fun i => CL5^[i] n % 2 = 1)).card = 2 ^ j * u ∧
    u % 2 = 1 ∧ U < u

end Collatz.S
