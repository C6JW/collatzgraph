import Collatz.S.S0135
import Collatz.S.S0255

namespace Collatz.S

/-- Bridge: Parity-blind spacing gives divergent-tail spacing -/
def S0256 : Prop := Collatz.S.S0255 → Collatz.S.S0135

end Collatz.S
