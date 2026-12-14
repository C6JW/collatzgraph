import Collatz.S.S0007
import Collatz.S.S0008
import Collatz.S.S0205
import Collatz.S.S0327

namespace Collatz.S

/-- Bridge: Height-uniform factor-2 linear telescoping + large-n CST + odd-heavy prefixes give S0205 -/
def S0329 : Prop := Collatz.S.S0327 → Collatz.S.S0008 → Collatz.S.S0007 → Collatz.S.S0205

end Collatz.S
