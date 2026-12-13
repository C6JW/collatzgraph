import Collatz.S.S0002
import Collatz.S.S0094
import Collatz.S.S0273

namespace Collatz.S

/-- Bridge: Polynomial glide ceiling excludes divergent orbits -/
def S0275 : Prop := Collatz.S.S0273 → Collatz.S.S0094 → Collatz.S.S0002

end Collatz.S
