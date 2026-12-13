import Collatz.Known.Tasks.T003
import Collatz.S.S0002
import Collatz.S.S0166
import Collatz.S.S0268

namespace Collatz.S

/-- Bridge: Polynomial coefficient stopping time plus kernel VU give finite coefficient stopping time -/
def S0272 : Prop := Collatz.S.S0268 → Collatz.S.S0166 → Collatz.Loop.T003_statement → Collatz.S.S0002

end Collatz.S
