import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

namespace Collatz.S

open Classical in
/-- Tao (2022), Theorem 1.3: for every `f : ℕ → ℝ` with `f N → +∞`, almost all `N`
(logarithmic density) satisfy `Col_min(N) < f(N)`. Stated as: the `1/n`-weighted share of the
exceptional `n ∈ [1, x]` (those whose whole `T`-orbit stays `≥ f n`) tends to 0.
(The minimum of the `T`-orbit equals the minimum of the `3N+1`/`N/2` orbit, since the extra
points `3n+1` exceed the preceding odd `n`.) -/
def S0019 : Prop :=
  ∀ f : ℕ → ℝ, (∀ M : ℝ, ∃ N0 : ℕ, ∀ N, N0 ≤ N → M ≤ f N) →
    ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x, X ≤ x →
      (∑ n ∈ Finset.Icc 1 x,
          (if (∀ k, f n ≤ ((T^[k] n : ℕ) : ℝ)) then (1 : ℝ) / n else 0))
        ≤ ε * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n

end Collatz.S
