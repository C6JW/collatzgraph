import Collatz.Defs
import Collatz.D.ThreeXMinusOne
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace Collatz.S

open BigOperators

/-- Negative integers always have a convergent parity series. For the `3x-1` map `Um3`
(the Collatz map `T` on the negative integers, `T(-m) = -Um3 m`) and every `m > 0`, all partial
sums `∑_{t<N} 2^t / 3^(b_t)` are strictly below `4m - 1`, where `b_t = oddCount Um3 m t`.
So the parity set `E = {x ∈ ℤ₂ : ∑ 2^t/3^(a_t(x)) < ∞}` of `S0130` contains every negative
integer, with no assumption on the `3x-1` orbit of `m`. -/
def S0241 : Prop :=
  ∀ m N : ℕ, 0 < m →
    ∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ (oddCount Collatz.D.Um3 m t) <
      4 * (m : ℝ) - 1

end Collatz.S
