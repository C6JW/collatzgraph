import Collatz.Defs
import Collatz.D.CarryLessGeneral

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- The same line as S0362 also carries divergence: for every `K ≥ 11` with `K ≡ 3 (mod 8)`, the
carry-less 7n+1 (`CLG 7`) orbit of `5 · 2^K + 7` is unbounded. -/
def S0500 : Prop :=
  ∀ K : ℕ, 11 ≤ K → K % 8 = 3 →
    ∀ B : ℕ, ∃ k : ℕ, B < (CLG 7)^[k] (5 * 2 ^ K + 7)

end Collatz.S
