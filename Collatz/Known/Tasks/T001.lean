import Collatz.Known.Goal
import Collatz.Known.Defs.Dichotomy

namespace Collatz.Loop

/-- T001 (TRANSLATE, structure). The Goal splits exactly into "no nontrivial cycle" and
"no divergent orbit"; and it is equivalent to "every n ≥ 2 eventually drops below itself"
(finite stopping time for all n ≥ 2). -/
def T001_statement : Prop :=
  (Goal ↔ NoNontrivialCycle ∧ NoDivergent) ∧
  (Goal ↔ ∀ n : ℕ, 2 ≤ n → ∃ k, T^[k] n < n)

end Collatz.Loop
