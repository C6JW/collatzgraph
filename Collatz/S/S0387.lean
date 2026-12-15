import Collatz.S.S0130
import Collatz.S.S0240
import Collatz.S.S0376
import Collatz.S.S0384

namespace Collatz.S

/-- Bridge: Sharp linearization plus the parity identity and S0130 give the 4n-1 series threshold -/
def S0387 : Prop := Collatz.S.S0376 → Collatz.S.S0240 → Collatz.S.S0130 → Collatz.S.S0384

end Collatz.S
