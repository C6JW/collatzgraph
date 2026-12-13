import Collatz.S.S0002
import Collatz.S.S0077
import Collatz.S.S0276

namespace Collatz.S

/-- Bridge: No late paradox plus the quantitative RT construction exclude divergence -/
def S0279 : Prop := Collatz.S.S0276 → Collatz.S.S0077 → Collatz.S.S0002

end Collatz.S
