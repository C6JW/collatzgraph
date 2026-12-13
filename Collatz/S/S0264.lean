import Collatz.Known.Tasks.T003
import Collatz.S.S0002
import Collatz.S.S0142
import Collatz.S.S0143
import Collatz.S.S0166

namespace Collatz.S

/-- Bridge: Tight head dip implies finite coefficient stopping time -/
def S0264 : Prop := Collatz.S.S0142 → Collatz.S.S0143 → Collatz.S.S0166 → Collatz.Loop.T003_statement → Collatz.S.S0002

end Collatz.S
