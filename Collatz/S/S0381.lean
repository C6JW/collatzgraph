import Collatz.Defs
import Collatz.D.ThreeXPlusD

namespace Collatz.S

open Collatz.D

/-- Height-normalized constant-factor CST, uniform over all `3x+d` worlds: there is a constant
`C` such that for every odd `d` not divisible by 3, every `x ≥ 2d` (the rational `x/d ≥ 2`) and
every `k`, if `C · d · 3^a < 2^k` (`a` = number of odd values among `x, …, (T3d d)^[k-1] x`), then
either the orbit goes below `x` at some step `j ≤ k`, or it repeats a value within the first `k`
steps. At `d = 1` this is `S0139`; `S0259` shows the factor `d` cannot be dropped. -/
def S0381 : Prop :=
  ∃ C : ℕ, ∀ d x k : ℕ, d % 2 = 1 → d % 3 ≠ 0 → 2 * d ≤ x →
    C * d * 3 ^ (oddCount (T3d d) x k) < 2 ^ k →
    (∃ j, j ≤ k ∧ (T3d d)^[j] x < x) ∨
      (∃ i j : ℕ, i < j ∧ j ≤ k ∧ (T3d d)^[i] x = (T3d d)^[j] x)

end Collatz.S
