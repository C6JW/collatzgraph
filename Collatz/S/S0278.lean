import Collatz.S.S0182
import Collatz.S.S0276

namespace Collatz.S

/-- Bridge: No late paradox above 4614 excludes nontrivial cycles -/
def S0278 : Prop := Collatz.S.S0276 → Collatz.S.S0182

end Collatz.S
