import Collatz.S.S0303
import Collatz.S.S0304

namespace Collatz.S

/-- Bridge: Twin isolated-halving statement gives the twin 2 mod 8 core (mirror of S0198) -/
def S0305 : Prop := Collatz.S.S0304 → Collatz.S.S0303

end Collatz.S
