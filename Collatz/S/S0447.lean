import Collatz.Defs
import Collatz.D.ThreeXPlusD
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Collatz.S

open Collatz.D

/-- The `d`-scaled analogue of the run-count-free dip bound `S0446` fails in some `3x+d` world,
even for a repetition-free segment far above the scale `d`: there are an odd `d` not divisible by
3, `n > 0` and `j > 0` such that `(T3d d)^[j] n = n` with `n, …, (T3d d)^[j-1] n` pairwise
distinct (a primitive cycle, traversed once), `3^q < 2^j` (`q` = number of odd values among
them), and a floor `y ≥ 2d` below every odd value of the cycle with
`(j log 2 - q log 3) · y > 4d`. (Expected witness: the balanced cycle with `j = 46`, `q = 29`,
`d = 2^46 - 3^29 = 1738366812781`, `n = 1436919762280970`, `y = 490121922519007`, its least
odd value; there `(j log 2 - q log 3) · y / d ≈ 7.05`.) -/
def S0447 : Prop :=
  ∃ d n j y : ℕ, d % 2 = 1 ∧ d % 3 ≠ 0 ∧ 0 < n ∧ 0 < j ∧ (T3d d)^[j] n = n ∧
    (∀ a b, a < b → b < j → (T3d d)^[a] n ≠ (T3d d)^[b] n) ∧
    3 ^ (oddCount (T3d d) n j) < 2 ^ j ∧ 2 * d ≤ y ∧
    (∀ i, i < j → (T3d d)^[i] n % 2 = 1 → y ≤ (T3d d)^[i] n) ∧
    4 * (d : ℝ) <
      ((j : ℝ) * Real.log 2 - (oddCount (T3d d) n j : ℝ) * Real.log 3) * (y : ℝ)

end Collatz.S
