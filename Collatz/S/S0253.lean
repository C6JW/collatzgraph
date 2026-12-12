import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace Collatz.S

open BigOperators

/-- Floor-free high-part harmonic decay. For all `n m N : ℕ`: if the values `T^[t] n` for
`t < N` are pairwise distinct, then the sum of `1 / T^[t] n` over those `t < N` with
`T^[t] n ≥ 32^m` is at most `1440 · (15/16)^m`. Unlike `S0223`, the segment may dip
arbitrarily low; only its visits at or above `32^m` are summed. -/
def S0253 : Prop :=
  ∀ n m N : ℕ, (∀ i j : ℕ, i < j → j < N → T^[i] n ≠ T^[j] n) →
    ∑ t ∈ (Finset.range N).filter (fun t => 32 ^ m ≤ T^[t] n), (1 : ℝ) / (T^[t] n : ℝ)
      ≤ 1440 * (15 / 16 : ℝ) ^ m

end Collatz.S
