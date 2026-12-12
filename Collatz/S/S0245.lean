import Collatz.S.S0133
import Collatz.S.S0134
import Collatz.S.S0244

namespace Collatz.S

/-- Bridge: Two-sided small-value escape plus halving/tripling growth bounds give long near-returns -/
def S0245 : Prop := Collatz.S.S0133 → Collatz.S.S0134 → Collatz.S.S0244

end Collatz.S
