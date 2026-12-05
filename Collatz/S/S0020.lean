import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Hercher (2023), Theorem 23, with the verification bound it uses (`X_0 = 704·2^60`, Barina):
if every `n ≤ 704·2^60` reaches 1, then every nontrivial cycle of `T` has at least 92 local
minima. A local minimum is a point reached by a halving step and left by a `(3n+1)/2` step, so
the count over one period `p` is `#{i < p : T^i x even, T^(i+1) x odd}`. -/
def S0020 : Prop :=
  VerifiedUpTo (704 * 2 ^ 60) →
    ∀ x p : ℕ, 3 ≤ x → 0 < p → T^[p] x = x →
      92 ≤ ((Finset.range p).filter
        (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card

end Collatz.S
