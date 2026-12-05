import Collatz.Defs

namespace Collatz.S

/-- The target: every positive integer reaches 1 under the Collatz map `T`
(`T n = n/2` for even `n`, `(3n+1)/2` for odd `n`).
"Solve" means: prove `Goal` or prove `¬ Goal`. -/
def Goal : Prop := ∀ n : ℕ, 0 < n → Collatz.Reaches Collatz.T n 1

end Collatz.S
