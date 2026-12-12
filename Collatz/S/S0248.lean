import Collatz.Defs
import Collatz.D.CarryLessFamily
import Mathlib.Data.Finset.Card

namespace Collatz.S

open Collatz.D.CarryLessFamily

/-- Carry-less Steiner classification: every `CL5` 1-cycle has period a power of 2. If
`CL5^[p] x = x` with `p > 0` and there is exactly one local minimum over the period
(exactly one index `i < p` with `CL5^[i] x` even and `CL5^[i+1] x` odd, as in `S0128`/`S0122`),
then `p = 2^j` for some `j`. (So the family `(x^2+x+1)^(2^m-1)` of `S0128` is, up to rotation,
the complete list of `CL5` 1-cycles.) -/
def S0248 : Prop :=
  ∀ x p : ℕ, 0 < p → CL5^[p] x = x →
    ((Finset.range p).filter
      (fun i => CL5^[i] x % 2 = 0 ∧ CL5^[i + 1] x % 2 = 1)).card = 1 →
    ∃ j : ℕ, p = 2 ^ j

end Collatz.S
