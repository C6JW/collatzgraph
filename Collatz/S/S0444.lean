import Collatz.Defs
import Collatz.D.ThreeXPlusD
import Mathlib.Data.Finset.Card

namespace Collatz.S

open Collatz.D

/-- The `d`-scaled analogue of the "Legendre regime is empty" hypothesis `S0324` fails in some
`3x+d` world: there are an odd `d` not divisible by 3, an `n > 0` and a length `j` such that
`3^q < 2^j` (`q` = number of odd values among `n, …, (T3d d)^[j-1] n`), `(T3d d)^[j] n = n`
(an exact cycle, so in particular a paradoxical segment), and every odd value among
`n, …, (T3d d)^[j-1] n` is at least `3 · d · q · (m+1)`, where `m` counts the indices `i < j`
with `(T3d d)^[i] n` even and `(T3d d)^[i+1] n` odd. (Expected witness:
`d = 2^301994 - 3^190537`, `n = 3^190537 - 2^190537`, `j = 301994`, a one-run cycle.) -/
def S0444 : Prop :=
  ∃ d n j : ℕ, d % 2 = 1 ∧ d % 3 ≠ 0 ∧ 0 < n ∧
    3 ^ (oddCount (T3d d) n j) < 2 ^ j ∧ (T3d d)^[j] n = n ∧
    ∀ i, i < j → (T3d d)^[i] n % 2 = 1 →
      3 * d * oddCount (T3d d) n j * (((Finset.range j).filter
        (fun i => (T3d d)^[i] n % 2 = 0 ∧ (T3d d)^[i + 1] n % 2 = 1)).card + 1) ≤
        (T3d d)^[i] n

end Collatz.S
