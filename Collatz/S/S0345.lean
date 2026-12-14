import Collatz.Known.Tasks.T003
import Collatz.S.S0070
import Collatz.S.S0344

namespace Collatz.S

/-- Bridge: Paradoxical dip plus affine form and odd-count growth bounds give long paradoxical segments -/
def S0345 : Prop := Collatz.S.S0070 → Collatz.Loop.T003_statement → Collatz.S.S0344

end Collatz.S
