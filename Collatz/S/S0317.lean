import Collatz.S.S0156
import Collatz.S.S0313
import Collatz.S.S0314

namespace Collatz.S

/-- Bridge: Positivity + zero-one law give log-almost all reach 1 -/
def S0317 : Prop := Collatz.S.S0314 → Collatz.S.S0313 → Collatz.S.S0156

end Collatz.S
