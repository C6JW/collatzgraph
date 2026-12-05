import Collatz.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Collatz.S

/-- Rhin (1987), effective linear independence measure for `1, log 2, log 3`, in the form used
in the 3x+1 literature (Simons–de Weger 2005; Rozier–Terracol 2026, Proposition 6.3):
for all integers `u0, u1, u2` with `H = max(|u1|, |u2|) ≥ 2`,
`|u0 + u1 log 2 + u2 log 3| ≥ H^(-13.3)`. -/
def S0035 : Prop :=
  ∀ u0 u1 u2 : ℤ, 2 ≤ max |u1| |u2| →
    (((max |u1| |u2| : ℤ) : ℝ) ^ (-(133 / 10 : ℝ))) ≤
      |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3|

end Collatz.S
