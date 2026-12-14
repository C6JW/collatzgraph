import Collatz.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Collatz.S

/-- Brox's finiteness for every constant: for every real `c` there is a bound `B` such that every
`x ≥ 3` on a cycle (`T^[p] x = x`, `p > 0`) with `K` odd steps and `m` local minima per period
(indices `i < p` with `T^i x` even and `T^(i+1) x` odd) satisfies `x ≤ B` whenever
`m < c · ln K`. Equivalently, `m / ln K → ∞` along nontrivial cycles. -/
def S0335 : Prop :=
  ∀ c : ℝ, ∃ B : ℕ, ∀ x p : ℕ, 3 ≤ x → 0 < p → T^[p] x = x →
    ((((Finset.range p).filter
        (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card : ℕ) : ℝ) <
      c * Real.log (oddCount T x p : ℝ) →
    x ≤ B

end Collatz.S
