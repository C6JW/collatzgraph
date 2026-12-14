import Collatz.S.S0070
import Collatz.S.S0333
import Collatz.S.S0354

namespace Collatz.S

/-- Bridge: Prefix telescoping + all-length dip give Brox for paradoxical segments -/
def S0356 : Prop := Collatz.S.S0333 → Collatz.S.S0070 → Collatz.S.S0354

end Collatz.S
