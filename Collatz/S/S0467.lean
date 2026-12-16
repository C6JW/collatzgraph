import Collatz.Defs
import Collatz.D.ThreeXMinusOne
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace Collatz.S

open BigOperators

/-- Sign-blind uniform gap for divergence on all of `ℤ`. There is one constant `c > 0` such that
for every `x > 0`:
* the `3x+1` orbit of `x` (map `T`) is unbounded iff every partial sum
  `∑_{t<N} 2^t / 3^(a_t)` (`a_t = oddCount T x t`) is at most `(4 - c)·x - 1`;
* the `3x-1` orbit of `x` (map `Um3`, i.e. `T` at the negative integer `-x`) is unbounded iff
  every partial sum `∑_{t<N} 2^t / 3^(b_t)` (`b_t = oddCount Um3 x t`) is at most `(4 - c)·x - 1`.
So on every nonzero integer, bounded orbits have parity sum `∞` or exactly `4|x| - 1`, and
divergent ones stay a fixed fraction below `4|x|`. -/
def S0467 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x : ℕ, 0 < x →
    (((∀ B : ℕ, ∃ j, B < T^[j] x) ↔
        ∀ N : ℕ, ∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ (oddCount T x t) ≤
          (4 - c) * (x : ℝ) - 1) ∧
      ((∀ B : ℕ, ∃ j, B < Collatz.D.Um3^[j] x) ↔
        ∀ N : ℕ, ∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ (oddCount Collatz.D.Um3 x t) ≤
          (4 - c) * (x : ℝ) - 1))

end Collatz.S
