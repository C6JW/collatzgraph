import Collatz.Defs
import Collatz.D.ThreeXPlusD
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log

namespace Collatz.S

open Collatz.D

/-- Height-uniform effective m-cycle bound over all `3x+d` worlds: there is a constant `C` such
that for every odd `d` not divisible by 3 and every cycle of `T3d d` (`(T3d d)^[p] x = x`,
`p > 0`), the number `K` of odd values among `x, …, (T3d d)^[p-1] x` satisfies
`K ≤ C^m · (⌊log₂ d⌋ + 1)`, where `m` is the number of local minima over the period (indices
`i < p` with `(T3d d)^[i] x` even and `(T3d d)^[i+1] x` odd). At `d = 1` this is `S0109`;
`S0217` shows the factor `log₂ d` cannot be dropped. -/
def S0326 : Prop :=
  ∃ C : ℕ, ∀ d x p : ℕ, d % 2 = 1 → d % 3 ≠ 0 → 0 < p → (T3d d)^[p] x = x →
    oddCount (T3d d) x p ≤
      C ^ ((Finset.range p).filter
        (fun i => (T3d d)^[i] x % 2 = 0 ∧ (T3d d)^[i + 1] x % 2 = 1)).card *
        (Nat.log 2 d + 1)

end Collatz.S
