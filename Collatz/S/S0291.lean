import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Parity-blind failure of `S0175` (the free-choice model of `S0255`). For every `N` there are
an integer start `y0 ≥ N`, a choice sequence `b : ℕ → Bool` and a real sequence `y` with
`y 0 = y0` and `y (i+1) = (3 · y i + 1) / 2` if `b i`, else `y (i+1) = y i / 2` (the choice does
not depend on parity), such that `y` never goes below `y0`, `y i → +∞`, and yet the coefficient
drops below 1: `3^(a_k) < 2^k` for some `k`, where `a_k` is the number of `i < k` with `b i`.
So "never-dropping start of an escaping orbit has infinite coefficient stopping time" fails for
arbitrarily large starts once parity is decoupled from the value. -/
def S0291 : Prop :=
  ∀ N : ℕ, ∃ (y0 : ℕ) (b : ℕ → Bool) (y : ℕ → ℝ),
    N ≤ y0 ∧ y 0 = (y0 : ℝ) ∧
    (∀ i, y (i + 1) = if b i then (3 * y i + 1) / 2 else y i / 2) ∧
    (∀ i, (y0 : ℝ) ≤ y i) ∧
    (∀ B : ℝ, ∃ i0 : ℕ, ∀ i, i0 ≤ i → B < y i) ∧
    ∃ k : ℕ, (3 : ℝ) ^ ((Finset.range k).filter (fun i => b i = true)).card < (2 : ℝ) ^ k

end Collatz.S
