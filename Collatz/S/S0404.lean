import Collatz.S.S0035
import Collatz.S.S0223
import Collatz.S.S0403

namespace Collatz.S

/-- Bridge: Segment harmonic bound plus Rhin give the finite one-scale certificate -/
def S0404 : Prop := Collatz.S.S0223 → Collatz.S.S0035 → Collatz.S.S0403

end Collatz.S
