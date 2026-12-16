import Collatz.Defs
import Collatz.D.CarryLessFamily
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic

namespace Collatz.S

open Collatz.D.CarryLessFamily

/-- Exact dyadic periodic-point count for carry-less 5n+1: for every `k ≥ 1`, with `P = 2^k`,
the number of positive `n` with `CL5^[P] n = n` is exactly the central binomial coefficient
`C(P, P/2)`. (All such `n` are below `2^(2P)`, so the count is taken over `n < 2^(2P)`.)
So every balanced parity word of length `P` is realised by exactly one positive periodic point. -/
def S0506 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ((Finset.range (2 ^ (2 ^ (k + 1)))).filter
      (fun n => 0 < n ∧ CL5^[2 ^ k] n = n)).card = Nat.choose (2 ^ k) (2 ^ (k - 1))

end Collatz.S
