import Collatz.Defs

/-! Loop round 1 (DEFINE). The two ways the Goal can fail, as named properties. -/

namespace Collatz.Loop

/-- No periodic point of `T` among positive integers except the trivial cycle 1 → 2 → 1. -/
def NoNontrivialCycle : Prop :=
  ∀ x p : ℕ, 0 < x → 0 < p → T^[p] x = x → x = 1 ∨ x = 2

/-- The `T`-orbit of `n` is bounded. -/
def BoundedOrbit (n : ℕ) : Prop := ∃ M, ∀ k, T^[k] n ≤ M

/-- No positive integer has an unbounded (divergent) `T`-orbit. -/
def NoDivergent : Prop := ∀ n : ℕ, 0 < n → BoundedOrbit n

end Collatz.Loop
