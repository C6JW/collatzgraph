import Collatz.Goal
import Collatz.S.S0003
import Collatz.S.S0004

namespace Collatz.S

/-- Bridge: Parity balance plus small-cycle exclusion give G -/
def S0006 : Prop := Collatz.S.S0003 → Collatz.S.S0004 → Collatz.S.Goal

end Collatz.S
