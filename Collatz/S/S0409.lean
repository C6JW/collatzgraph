import Collatz.S.S0004
import Collatz.S.S0182
import Collatz.S.S0406

namespace Collatz.S

/-- Bridge: Backward density <= 5/8 at every root excludes nontrivial cycles -/
def S0409 : Prop := Collatz.S.S0406 → Collatz.S.S0004 → Collatz.S.S0182

end Collatz.S
