import Collatz.Defs
import Collatz.D.CarryLessGeneral

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- For every `K ≡ 1 (mod 4)`, the carry-less 7n+1 (`CLG 7`) orbit of `5 · 2^K + 7` is eventually
periodic: some iterate `(CLG 7)^[i]` of it returns to itself after `p > 0` further steps. -/
def S0501 : Prop :=
  ∀ K : ℕ, K % 4 = 1 →
    ∃ i p : ℕ, 0 < p ∧
      (CLG 7)^[i + p] (5 * 2 ^ K + 7) = (CLG 7)^[i] (5 * 2 ^ K + 7)

end Collatz.S
