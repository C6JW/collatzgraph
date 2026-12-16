import Collatz.Defs
import Collatz.D.CarryLessGeneral
import Collatz.D.StretchCL

namespace Collatz.S

open Collatz.D.CarryLessGeneral Collatz.D.StretchCL

/-- Converse of the tripling semiconjugacy for `m = 9 = x^3+1` (where `9^3 = 15(x^3)` and
`A = 87 = x^6+x^4+x^2+x+1`): every `n` whose `CLG 9`-parity sequence is tripled (letters
`3i, 3i+1, 3i+2` agree for all `i`) has the form `n = 87 · g(x^3)` for some `g`. -/
def S0492 : Prop :=
  ∀ n : ℕ,
    (∀ i : ℕ, (CLG 9)^[3 * i] n % 2 = (CLG 9)^[3 * i + 1] n % 2 ∧
      (CLG 9)^[3 * i + 1] n % 2 = (CLG 9)^[3 * i + 2] n % 2) →
    ∃ g : ℕ, n = clMulG 87 (spread 3 g)

end Collatz.S
