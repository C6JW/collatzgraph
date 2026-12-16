import Collatz.S.S0035
import Collatz.S.S0327
import Collatz.S.S0449

namespace Collatz.S

/-- Bridge: Height-uniform linear telescoping + Rhin give the height-uniform near-linear cycle bound -/
def S0451 : Prop := Collatz.S.S0327 → Collatz.S.S0035 → Collatz.S.S0449

end Collatz.S
