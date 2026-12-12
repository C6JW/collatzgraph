import Collatz.Defs
import Collatz.D.CarryLessGeneral

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- Converse of `S0125` for `m = 5` (where `m + x = x^2+x+1` is squarefree): every `n` whose
`CLG 5`-parity sequence is doubled (letters `2i` and `2i+1` agree for all `i`) lies in the image
of the doubling map `D(g) = (5 xor 2) ⊗ g ⊗ g`, i.e. `n = clMulG 7 (clMulG g g)` for some `g`. -/
def S0231 : Prop :=
  ∀ n : ℕ, (∀ i : ℕ, (CLG 5)^[2 * i] n % 2 = (CLG 5)^[2 * i + 1] n % 2) →
    ∃ g : ℕ, n = clMulG (5 ^^^ 2) (clMulG g g)

end Collatz.S
