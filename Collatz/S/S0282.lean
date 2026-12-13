import Collatz.Goal
import Collatz.S.S0153
import Collatz.S.S0280

namespace Collatz.S

/-- Bridge: Under G, slow ancestry is automatically strict -/
def S0282 : Prop := Collatz.S.Goal → Collatz.S.S0153 → Collatz.S.S0280

end Collatz.S
