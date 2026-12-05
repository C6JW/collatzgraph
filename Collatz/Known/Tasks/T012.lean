import Collatz.Known.Defs.Dichotomy
import Collatz.Known.Defs.Stopping

namespace Collatz.Loop

/-- T012 (TRANSLATE, links D3 to D2). A divergent orbit contains infinitely many points
`m ≥ 2` that never drop below themselves (e.g. each point that is the minimum of its own
future). Hence "only finitely many `n ≥ 2` have infinite stopping time" already implies
`NoDivergent`; Terras (T007) gives only density 0 for that set. -/
def T012_statement : Prop :=
  ∀ n : ℕ, ¬ BoundedOrbit n →
    Set.Infinite {m : ℕ | 2 ≤ m ∧ NoStop m ∧ ∃ j, T^[j] n = m}

end Collatz.Loop
