import Collatz.Defs
import Collatz.D.ThreeXPlusD
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log

namespace Collatz.S

open Collatz.D

/-- Height-uniform near-linear run count for cycles of every `3x+d` world: there is a constant
`C` such that for every odd `d` not divisible by 3 and every cycle of `T3d d`
(`(T3d d)^[p] x = x`, `p > 0`), the number `K` of odd values among `x, …, (T3d d)^[p-1] x`
satisfies `K ≤ C · (m + 1) · (⌊log₂ d⌋ + ⌊log₂ p⌋ + 1)`, where `m` is the number of local minima
over the period (indices `i < p` with `(T3d d)^[i] x` even and `(T3d d)^[i+1] x` odd).
This is `S0326` with the factor `C^m` replaced by `C · (m+1) · log p`; at `d = 1` it gives the
open cycle statement `S0371`. -/
def S0449 : Prop :=
  ∃ C : ℕ, ∀ d x p : ℕ, d % 2 = 1 → d % 3 ≠ 0 → 0 < p → (T3d d)^[p] x = x →
    oddCount (T3d d) x p ≤
      C * (((Finset.range p).filter
        (fun i => (T3d d)^[i] x % 2 = 0 ∧ (T3d d)^[i + 1] x % 2 = 1)).card + 1) *
        (Nat.log 2 d + Nat.log 2 p + 1)

end Collatz.S
