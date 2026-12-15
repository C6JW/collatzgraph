import Collatz.Defs
import Mathlib.Data.Set.Card

namespace Collatz.S

/-- Counterexamples are polynomially many in every dyadic residue class: if some `n0 > 0` does
not reach 1, then for every `k` and every residue `r < 2^k` there are `C > 0` and `x0` such
that for all `x ≥ x0`, `x ≤ C · #{n : 0 < n ≤ x, n ≡ r (mod 2^k), n does not reach 1}^3`. -/
def S0398 : Prop :=
  ∀ n0 : ℕ, 0 < n0 → ¬ Reaches T n0 1 →
    ∀ k r : ℕ, r < 2 ^ k →
      ∃ C x0 : ℕ, 0 < C ∧ ∀ x : ℕ, x0 ≤ x →
        x ≤ C * (Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ n % 2 ^ k = r ∧ ¬ Reaches T n 1}) ^ 3

end Collatz.S
