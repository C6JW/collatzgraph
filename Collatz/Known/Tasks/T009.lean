import Collatz.Known.Defs.Dichotomy

namespace Collatz.Loop

/-- T009 (TRANSLATE, 2-adic shadow of T002). An orbit is bounded iff its parity sequence is
eventually periodic. So `NoDivergent` says: every positive integer has an eventually periodic
parity sequence (the integer case of Lagarias's periodicity conjecture). -/
def T009_statement : Prop :=
  ∀ n : ℕ, BoundedOrbit n ↔
    ∃ K p : ℕ, 0 < p ∧ ∀ i, K ≤ i → T^[i + p] n % 2 = T^[i] n % 2

end Collatz.Loop
