import Collatz.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Collatz.D

/-- The Collatz map `T` on the rationals (meant for odd denominators, i.e. on `ℚ ∩ ℤ₂`):
`x/2` if the numerator of `x` is even, `(3x+1)/2` if it is odd. For `x` with odd denominator
the numerator's parity is the 2-adic parity of `x`, so this is the 2-adic map `T` restricted to
`ℚ ∩ ℤ₂`. On integers it agrees with `T`, and `TQ (-m) = -(Um3 m)`. -/
def TQ (x : ℚ) : ℚ := if x.num % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Number of odd points (odd numerator) among `x, TQ x, …, TQ^[t-1] x`. -/
def oddCountQ (x : ℚ) (t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun j => (TQ^[j] x).num % 2 ≠ 0)).card

end Collatz.D
