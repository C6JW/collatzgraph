import Collatz.S.S0312
import Collatz.S.S0313
import Collatz.S.S0438

namespace Collatz.S

/-- Bridge: Zero-one law plus a positive component gives a density-1 component -/
def S0442 : Prop := Collatz.S.S0313 → Collatz.S.S0312 → Collatz.S.S0438

end Collatz.S
