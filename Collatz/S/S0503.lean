import Collatz.Defs
import Collatz.D.CarryLessGeneral
import Mathlib.Data.Finset.Card

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- Carry-less Steiner in every carry-less world (all-`m` form of `S0248`). Let `m ≥ 5` be odd.
If `n > 0` is `CLG m`-periodic, `(CLG m)^[p] n = n` with `p > 0`, and the cycle has exactly one
local minimum per period (exactly one index `i < p` with `(CLG m)^[i] n` even and
`(CLG m)^[i+1] n` odd), then the number of odd iterates among `n, …, (CLG m)^[p-1] n` is a
power of 2. -/
def S0503 : Prop :=
  ∀ m n p : ℕ, m % 2 = 1 → 5 ≤ m → 0 < n → 0 < p → (CLG m)^[p] n = n →
    ((Finset.range p).filter
      (fun i => (CLG m)^[i] n % 2 = 0 ∧ (CLG m)^[i + 1] n % 2 = 1)).card = 1 →
    ∃ j : ℕ, ((Finset.range p).filter (fun i => (CLG m)^[i] n % 2 = 1)).card = 2 ^ j

end Collatz.S
