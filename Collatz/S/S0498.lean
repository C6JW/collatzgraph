import Collatz.S.S0035
import Collatz.S.S0162
import Collatz.S.S0360
import Collatz.S.S0496

namespace Collatz.S

/-- Bridge: S0360 + glide growth bound + Rhin give no near-flat first drops at all lengths -/
def S0498 : Prop := Collatz.S.S0360 → Collatz.S.S0162 → Collatz.S.S0035 → Collatz.S.S0496

end Collatz.S
