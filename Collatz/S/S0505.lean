import Collatz.Defs
import Collatz.D.CarryLessFamily
import Mathlib.Data.Finset.Card

namespace Collatz.S

open Collatz.D.CarryLessFamily

/-- Explicit odd-part bound for carry-less 5n+1 cycles: if `n > 0` has minimal `CL5`-period
`p > 0` and the number of odd iterates among `n, …, CL5^[p-1] n` is `2^j · u` with `u` odd,
then `u ≤ 2^j`. (Equivalently `p ≤ 2 · 4^j`: the odd part of a cycle length is at most its
2-adic part.) -/
def S0505 : Prop :=
  ∀ n p j u : ℕ, 0 < n → 0 < p → CL5^[p] n = n →
    (∀ q : ℕ, 0 < q → q < p → CL5^[q] n ≠ n) →
    ((Finset.range p).filter (fun i => CL5^[i] n % 2 = 1)).card = 2 ^ j * u →
    u % 2 = 1 → u ≤ 2 ^ j

end Collatz.S
