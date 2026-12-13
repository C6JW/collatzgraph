import Collatz.Known.Tasks.T003
import Collatz.S.S0149
import Collatz.S.S0268

namespace Collatz.S

/-- Bridge: Polynomial stopping time implies polynomial coefficient stopping time -/
def S0271 : Prop := Collatz.S.S0149 → Collatz.Loop.T003_statement → Collatz.S.S0268

end Collatz.S
