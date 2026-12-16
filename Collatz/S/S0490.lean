import Collatz.S.S0229
import Collatz.S.S0489

namespace Collatz.S

/-- Bridge: A log4 mismatch bound over Z would give S0229 -/
def S0490 : Prop := (¬ Collatz.S.S0489) → Collatz.S.S0229

end Collatz.S
