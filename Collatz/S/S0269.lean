import Collatz.Known.Tasks.T003
import Collatz.S.S0143
import Collatz.S.S0267
import Collatz.S.S0268

namespace Collatz.S

/-- Bridge: Unconditional dichotomy + tight head dip give polynomial coefficient stopping time -/
def S0269 : Prop := Collatz.S.S0267 → Collatz.S.S0143 → Collatz.Loop.T003_statement → Collatz.S.S0268

end Collatz.S
