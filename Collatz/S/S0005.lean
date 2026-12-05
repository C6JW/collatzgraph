import Collatz.Goal
import Collatz.S.S0001
import Collatz.S.S0002

namespace Collatz.S

/-- Bridge: CST + finite coefficient stopping time give G -/
def S0005 : Prop := Collatz.S.S0001 → Collatz.S.S0002 → Collatz.S.Goal

end Collatz.S
