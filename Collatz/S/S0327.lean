import Collatz.Defs
import Collatz.D.ThreeXPlusD
import Mathlib.Data.Finset.Card

namespace Collatz.S

open Collatz.D

/-- Height-uniform linear telescoping over all `3x+d` worlds, with a factor 2: for every odd `d`
not divisible by 3, every `n` and every prefix length `k`, the number `a` of odd values among
`n, …, (T3d d)^[k-1] n` satisfies `2^a ≤ (n+d)^(2(m+1))`, i.e. `a ≤ 2(m+1) · log₂(n+d)`, where
`m` counts the indices `i < k` with `(T3d d)^[i] n` even and `(T3d d)^[i+1] n` odd. At `d = 1`
this is `S0204` with exponent `2(m+1)` instead of `m+1`. -/
def S0327 : Prop :=
  ∀ d n k : ℕ, d % 2 = 1 → d % 3 ≠ 0 →
    2 ^ (oddCount (T3d d) n k) ≤
      (n + d) ^ (2 * (((Finset.range k).filter
        (fun i => (T3d d)^[i] n % 2 = 0 ∧ (T3d d)^[i + 1] n % 2 = 1)).card + 1))

end Collatz.S
