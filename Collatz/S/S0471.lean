import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Intervals

namespace Collatz.S

open BigOperators

/-- Logarithmic lingering bound for pre-drop parity sums. There is a constant `C` such that for
every `n ≥ 2` and every `N`: if the orbit values `T^[t] n` for `t < N` are all `≥ n` and pairwise
distinct, then the parity partial sum `∑_{t<N} 2^t / 3^(a_t)` (`a_t = oddCount T n t`) is at most
`C · (⌊log₂ n⌋ + 1)`. (By `S0240` each term equals `R_t / T^[t] n` with `n ≤ R_t`, so the sum
measures how long the orbit lingers near its starting value before dropping.) -/
def S0471 : Prop :=
  ∃ C : ℕ, ∀ n N : ℕ, 2 ≤ n → (∀ t, t < N → n ≤ T^[t] n) →
    (∀ i j, i < j → j < N → T^[i] n ≠ T^[j] n) →
      ∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ (oddCount T n t) ≤
        (C : ℝ) * ((Nat.log 2 n : ℝ) + 1)

end Collatz.S
