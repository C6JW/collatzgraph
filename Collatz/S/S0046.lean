import Collatz.Defs
import Collatz.D.DropsWithin
import Collatz.S.S0022
import Collatz.S.S0041

namespace Collatz.S

/-- Import form of S0022 (K018 style; the external computation enters only as a hypothesis):
if the Diophantine reduction `S0041` holds and every `2 ≤ n ≤ 1.5·10^9` drops below itself within
400 steps of `T` (glide records: the largest glide below `1.5·10^9` is 649 standard steps at
`n = 1200991791`, i.e. 398 steps of `T`), then `S0022` holds. -/
def S0046 : Prop :=
  S0041 → DropsWithin 1500000000 400 → S0022

end Collatz.S
