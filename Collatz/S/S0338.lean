import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Collatz.S

/-- Entropy visit count. There is a constant `C` such that for all `n N X : ℕ`: if the values
`T^[t] n` for `t < N` are pairwise distinct, then the number of times `t < N` with
`T^[t] n < X` is at most `C · X^(19/20)`. (The exponent `19/20` is just above the binary
entropy `H(log₃ 2) ≈ 0.94996`; the bound is uniform in the start `n` and the length `N`.) -/
def S0338 : Prop :=
  ∃ C : ℝ, ∀ n N X : ℕ, (∀ i j : ℕ, i < j → j < N → T^[i] n ≠ T^[j] n) →
    ((((Finset.range N).filter (fun t => T^[t] n < X)).card : ℕ) : ℝ) ≤
      C * (X : ℝ) ^ ((19 : ℝ) / 20)

end Collatz.S
