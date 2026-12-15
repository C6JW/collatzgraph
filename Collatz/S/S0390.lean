import Collatz.Defs
import Collatz.D.CarryLessGeneral
import Mathlib.Data.Finset.Card

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- Bounded odd parts in carry-less worlds of degree at least 3. For every odd `m ≥ 9`
(multiplier polynomial of degree `d ≥ 3`) there is a bound `U` such that every positive
`CLG m` cycle has odd-step count `a = 2^j · u` (`u` odd) with `u ≤ U`. That is: if `n > 0`,
`p > 0`, `(CLG m)^[p] n = n`, and the number of odd iterates among
`n, …, (CLG m)^[p-1] n` equals `2^j · u` with `u` odd, then `u ≤ U`. -/
def S0390 : Prop :=
  ∀ m : ℕ, m % 2 = 1 → 9 ≤ m → ∃ U : ℕ, ∀ n p j u : ℕ, 0 < n → 0 < p →
    (CLG m)^[p] n = n →
    ((Finset.range p).filter (fun i => (CLG m)^[i] n % 2 = 1)).card = 2 ^ j * u →
    u % 2 = 1 → u ≤ U

end Collatz.S
