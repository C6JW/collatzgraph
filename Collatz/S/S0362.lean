import Collatz.Defs
import Collatz.D.CarryLessGeneral
import Mathlib.Data.Nat.Log

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- The S0230 cycle family extends from `K = 2^m` to every `K ≡ 0 (mod 4)`: for every `K ≥ 4`
with `4 ∣ K`, the number `5 · 2^K + 7` (polynomial `(x^2+1)x^K + x^2+x+1`) is a periodic point of
carry-less 7n+1 (`CLG 7`), with period dividing `4 · 2^⌊log₂ K⌋`. -/
def S0362 : Prop :=
  ∀ K : ℕ, 4 ≤ K → K % 4 = 0 →
    (CLG 7)^[4 * 2 ^ Nat.log 2 K] (5 * 2 ^ K + 7) = 5 * 2 ^ K + 7

end Collatz.S
