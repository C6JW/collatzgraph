import Collatz.S.S0004
import Collatz.S.S0035
import Collatz.S.S0334
import Collatz.S.S0335

namespace Collatz.S

/-- Bridge: Subexponential telescoping + Rhin + odd density give Brox for every constant -/
def S0337 : Prop := Collatz.S.S0334 → Collatz.S.S0035 → Collatz.S.S0004 → Collatz.S.S0335

end Collatz.S
