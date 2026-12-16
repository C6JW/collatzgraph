import Collatz.S.S0183
import Collatz.S.S0371
import Collatz.S.S0472

namespace Collatz.S

/-- Bridge: Free-window telescoping + cycle minimum bound give near-linear cycle run count -/
def S0476 : Prop := Collatz.S.S0472 → Collatz.S.S0183 → Collatz.S.S0371

end Collatz.S
