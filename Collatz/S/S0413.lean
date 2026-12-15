import Collatz.S.S0182
import Collatz.S.S0406
import Collatz.S.S0411

namespace Collatz.S

/-- Bridge: First-hit upper density plus no nontrivial cycles gives S0406 -/
def S0413 : Prop := Collatz.S.S0411 → Collatz.S.S0182 → Collatz.S.S0406

end Collatz.S
