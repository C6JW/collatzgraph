import Collatz.Defs
import Collatz.D.CarryLessGeneral

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- Every odd number divides some minimal cycle length of carry-less 7n+1: for every odd `o`
there is a positive `n` that is periodic under `CLG 7` with minimal period `p` (so
`(CLG 7)^[p] n = n` and no smaller positive `q` returns to `n`), and `o ∣ p`. -/
def S0363 : Prop :=
  ∀ o : ℕ, o % 2 = 1 → ∃ n p : ℕ, 0 < n ∧ 0 < p ∧ o ∣ p ∧ (CLG 7)^[p] n = n ∧
    ∀ q : ℕ, 0 < q → q < p → (CLG 7)^[q] n ≠ n

end Collatz.S
