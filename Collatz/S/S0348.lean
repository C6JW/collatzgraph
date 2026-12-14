import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Collatz.S

/-- Sparse exact-3/2 clean-scale criterion. Call `X` clean if every integer `m` with
`X ≤ m < 3X/2` has finite coefficient stopping time. Suppose that for every `A : ℕ` and every
real `B` there is a finite set `s` of clean `X > A` with `∑_{X ∈ s} X^(-19/20) > B` (the clean
scales above every `A` have divergent `X^(-19/20)`-weight). Then every orbit of a positive
integer is bounded. The ratio is exactly `3/2` (no `1 + 1/r`), and the clean scales may be
sparse. -/
def S0348 : Prop :=
  (∀ A : ℕ, ∀ B : ℝ, ∃ s : Finset ℕ,
      (∀ X ∈ s, A < X ∧
        ∀ m : ℕ, X ≤ m → 2 * m < 3 * X → ∃ k, 3 ^ (oddCount T m k) < 2 ^ k) ∧
      B < s.sum (fun X : ℕ => (X : ℝ) ^ (-(19 : ℝ) / 20))) →
    ∀ n : ℕ, 0 < n → ∃ B : ℕ, ∀ j, T^[j] n ≤ B

end Collatz.S
