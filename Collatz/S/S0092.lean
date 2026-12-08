import Collatz.Defs
import Collatz.D.DropsWithin
import Collatz.S.S0001
import Collatz.S.S0023

namespace Collatz.S

/-- The CST route after `S0046`: given the glide-record import
`DropsWithin 1500000000 400` (every `2 ≤ n ≤ 1.5·10^9` goes below itself within 400 steps),
the long-`τ` growth bound `S0023` alone implies Terras's coefficient stopping time
conjecture `S0001`. -/
def S0092 : Prop :=
  DropsWithin 1500000000 400 → S0023 → S0001

end Collatz.S
