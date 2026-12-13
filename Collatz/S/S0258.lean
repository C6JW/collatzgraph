import Collatz.Defs
import Collatz.D.CarryLessFamily
import Mathlib.Data.Finset.Card

namespace Collatz.S

open Collatz.D.CarryLessFamily

/-- Carry-less linear telescoping on cycles: every element `x ≥ 3` of a `CL5`-cycle of period
`p > 0` satisfies `2^K ≤ (x+1)^(m+1)`, where `K = oddCount CL5 x p` and `m` is the number of
local minima over the period (indices `i < p` with `CL5^[i] x` even and `CL5^[i+1] x` odd).
This is `S0129` with the doubly exponential `2^m` replaced by `m + 1` (the cycle form of the
`S0204` shape, in the CL5 world). -/
def S0258 : Prop :=
  ∀ x p : ℕ, 3 ≤ x → 0 < p → CL5^[p] x = x →
    2 ^ (oddCount CL5 x p) ≤
      (x + 1) ^ (((Finset.range p).filter
        (fun i => CL5^[i] x % 2 = 0 ∧ CL5^[i + 1] x % 2 = 1)).card + 1)

end Collatz.S
