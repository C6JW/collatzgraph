import Collatz.Goal
import Collatz.S.S0036

namespace Collatz.S

/-- Bridge: No large paradoxical start implies Collatz (Rozier-Terracol Cor. 3.3) -/
def S0039 : Prop := Collatz.S.S0036 → Collatz.S.Goal

end Collatz.S
