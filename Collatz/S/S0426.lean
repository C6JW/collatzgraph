import Collatz.S.S0306
import Collatz.S.S0424

namespace Collatz.S

/-- Bridge: Telescoping S0306 along the tau-chain gives near-returns at every record -/
def S0426 : Prop := Collatz.S.S0306 → Collatz.S.S0424

end Collatz.S
