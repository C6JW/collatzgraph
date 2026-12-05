import Collatz.Defs

namespace Collatz.Loop

/-- The target. "Solve" means: prove `Goal` or prove `¬ Goal`. -/
def Goal : Prop := ∀ n : ℕ, 0 < n → Reaches T n 1

end Collatz.Loop
