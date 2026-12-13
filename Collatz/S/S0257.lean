import Collatz.Defs
import Collatz.D.CarryLessFamily
import Mathlib.Data.Finset.Card

namespace Collatz.S

open Collatz.D.CarryLessFamily

/-- Carry-less linear telescoping on orbit prefixes (CL5 analogue of `S0204`, with constant 3):
for every `n` and every prefix length `k`, the number `a = oddCount CL5 n k` of odd values among
`n, CL5 n, …, CL5^[k-1] n` satisfies `2^a ≤ (n+1)^(3·(m+1))`, where `m` counts the indices
`i < k` with `CL5^[i] n` even and `CL5^[i+1] n` odd (same count as in `S0114`/`S0204`).
Equivalently `a ≤ 3 (m+1) log₂(n+1)`: linear, not doubly exponential, in the number of runs. -/
def S0257 : Prop :=
  ∀ n k : ℕ,
    2 ^ (oddCount CL5 n k) ≤
      (n + 1) ^ (3 * (((Finset.range k).filter
        (fun i => CL5^[i] n % 2 = 0 ∧ CL5^[i + 1] n % 2 = 1)).card + 1))

end Collatz.S
