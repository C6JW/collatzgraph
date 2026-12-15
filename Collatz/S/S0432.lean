import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

namespace Collatz.S

open Classical in
/-- `T`-invariant sets are equidistributed in every residue class, for every modulus `q`
(not only `q = 2^k`): if `A n ↔ A (T n)` for all `n > 0`, then for every `q > 0` and `r < q`
the `1/n`-weighted mass of `A ∩ {n ≡ r mod q}` in `[1, x]` minus `1/q` times the mass of `A`
in `[1, x]` is at most `ε` times the harmonic sum, for all large `x`. -/
def S0432 : Prop :=
  ∀ A : ℕ → Prop, (∀ n, 0 < n → (A n ↔ A (T n))) →
    ∀ q r : ℕ, 0 < q → r < q → ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x, X ≤ x →
      |(∑ n ∈ Finset.Icc 1 x, (if (A n ∧ n % q = r) then (1 : ℝ) / n else 0))
          - (1 / (q : ℝ)) * ∑ n ∈ Finset.Icc 1 x, (if A n then (1 : ℝ) / n else 0)|
        ≤ ε * ∑ n ∈ Finset.Icc 1 x, (1 : ℝ) / n

end Collatz.S
