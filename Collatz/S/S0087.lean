import Collatz.Known.Tasks.T003
import Collatz.S.S0053
import Collatz.S.S0085
import Collatz.S.S0086

namespace Collatz.S

/-- Bridge: Odd-heavy rising windows + lower-side Farey lemma + affine form give no near-flat windows -/
def S0087 : Prop := Collatz.S.S0053 → Collatz.S.S0085 → Collatz.Loop.T003_statement → Collatz.S.S0086

end Collatz.S
