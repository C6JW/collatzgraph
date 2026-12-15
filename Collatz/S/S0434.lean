import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace Collatz.S

open Classical in
/-- Every `T`-invariant set has a natural density: if `A n ↔ A (T n)` for all `n > 0`, then
there is a real `d` with `|#{n ∈ [1, x] : A n} - d·x| ≤ ε·x` for all large `x`. -/
def S0434 : Prop :=
  ∀ A : ℕ → Prop, (∀ n, 0 < n → (A n ↔ A (T n))) →
    ∃ d : ℝ, ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x, X ≤ x →
      |(((Finset.Icc 1 x).filter (fun n => A n)).card : ℝ) - d * x| ≤ ε * x

end Collatz.S
