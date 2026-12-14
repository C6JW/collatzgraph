import Collatz.Defs
import Mathlib.Algebra.BigOperators.Intervals

namespace Collatz.S

/-- Logarithmic occupation. There is a constant `C` such that for all `n N k : ℕ`: if the values
`T^[t] n` for `t < N` are pairwise distinct, then the number of times `t < N` with
`T^[t] n < 2^k` is at most `C · (k + 1)`. That is, a repetition-free orbit segment spends only
`O(log X)` steps below `X`, uniformly in its start and length. -/
def S0339 : Prop :=
  ∃ C : ℕ, ∀ n N k : ℕ, (∀ i j : ℕ, i < j → j < N → T^[i] n ≠ T^[j] n) →
    ((Finset.range N).filter (fun t => T^[t] n < 2 ^ k)).card ≤ C * (k + 1)

end Collatz.S
