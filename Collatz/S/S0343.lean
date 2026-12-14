import Collatz.S.S0225
import Collatz.S.S0250
import Collatz.S.S0342

namespace Collatz.S

/-- Bridge: First-passage rule plus S0225 give the exact divergence threshold -/
def S0343 : Prop := Collatz.S.S0250 → Collatz.S.S0225 → Collatz.S.S0342

end Collatz.S
