import Collatz.Defs
import Collatz.D.ThreeXPlusD
import Mathlib.Data.Finset.Card

namespace Collatz.S

open Collatz.D

/-- The exact shape of the linear telescoping conjecture `S0204` fails in infinitely many `3x+d`
worlds: for every `B` there are an odd `d > B` not divisible by 3, an `n > 0` and a prefix
length `k` such that `(n+d)^(m+1) < 2^a`, where `a` is the number of odd values among
`n, …, (T3d d)^[k-1] n` and `m` counts the indices `i < k` with `(T3d d)^[i] n` even and
`(T3d d)^[i+1] n` odd. (Example: `d = 13`, `n = 19`, `k = 13` gives `a = 12`, `m = 1`,
`32^2 < 2^12`.) -/
def S0328 : Prop :=
  ∀ B : ℕ, ∃ d n k : ℕ, d % 2 = 1 ∧ d % 3 ≠ 0 ∧ B < d ∧ 0 < n ∧
    (n + d) ^ (((Finset.range k).filter
        (fun i => (T3d d)^[i] n % 2 = 0 ∧ (T3d d)^[i + 1] n % 2 = 1)).card + 1) <
      2 ^ (oddCount (T3d d) n k)

end Collatz.S
