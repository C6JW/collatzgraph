import Collatz.Known.Tasks.T003
import Collatz.S.S0166
import Collatz.S.S0292

namespace Collatz.S

/-- Bridge: Kernel VU gives the run-sum cycle inequality -/
def S0296 : Prop := Collatz.S.S0166 → Collatz.Loop.T003_statement → Collatz.S.S0292

end Collatz.S
