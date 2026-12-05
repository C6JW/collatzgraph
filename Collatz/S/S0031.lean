import Collatz.Goal
import Collatz.S.S0007
import Collatz.S.S0029

namespace Collatz.S

/-- Bridge: Finite 5/8-stopping time implies the Goal -/
def S0031 : Prop := Collatz.S.S0029 → Collatz.S.S0007 → Collatz.S.Goal

end Collatz.S
