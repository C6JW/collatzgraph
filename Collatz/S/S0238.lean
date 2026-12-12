import Collatz.Known.Tasks.T003
import Collatz.S.S0035
import Collatz.S.S0036
import Collatz.S.S0166
import Collatz.S.S0234

namespace Collatz.S

/-- Bridge: Rozier-Terracol + Rhin + affine form + verification give no near-flat rising windows -/
def S0238 : Prop := Collatz.S.S0036 → Collatz.S.S0035 → Collatz.Loop.T003_statement → Collatz.S.S0166 → Collatz.S.S0234

end Collatz.S
