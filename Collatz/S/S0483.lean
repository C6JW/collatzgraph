import Collatz.S.S0035
import Collatz.S.S0418
import Collatz.S.S0482

namespace Collatz.S

/-- Bridge: Sharp prefix telescoping + Rhin give Brox for tight prefixes -/
def S0483 : Prop := Collatz.S.S0418 → Collatz.S.S0035 → Collatz.S.S0482

end Collatz.S
