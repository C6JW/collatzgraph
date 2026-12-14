import Collatz.S.S0131
import Collatz.S.S0240
import Collatz.S.S0350

namespace Collatz.S

/-- Bridge: Exact identity plus floor-decaying harmonic bound give the sublinear parity sum -/
def S0352 : Prop := Collatz.S.S0240 → Collatz.S.S0131 → Collatz.S.S0350

end Collatz.S
