import Collatz.S.S0002
import Collatz.S.S0066
import Collatz.S.S0094
import Collatz.S.S0300

namespace Collatz.S

/-- Bridge: Isolated-halving cycle exclusion plus no divergence give S0066 -/
def S0302 : Prop := Collatz.S.S0300 → Collatz.S.S0002 → Collatz.S.S0094 → Collatz.S.S0066

end Collatz.S
