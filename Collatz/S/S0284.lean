import Collatz.S.S0172
import Collatz.S.S0268
import Collatz.S.S0283

namespace Collatz.S

/-- Bridge: Coefficient-glide ceiling plus effective S0093 give polynomial coefficient stopping time (no cycle exclusion) -/
def S0284 : Prop := Collatz.S.S0283 → Collatz.S.S0172 → Collatz.S.S0268

end Collatz.S
