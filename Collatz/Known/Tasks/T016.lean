import Collatz.Defs
import Mathlib.Data.Set.Card

namespace Collatz.Loop

/-- T016 (IMPORT, stated whole: Krasikov 1989, Internat. J. Math. Math. Sci. 12, 791–796;
direction D5). `#{n ≤ x : n reaches 1} ≥ c · x^(3/7)`, stated without roots as
`x^3 ≤ C · #^7`. Krasikov's route: difference inequalities for the counting functions of the
backward tree split by residue mod 9 (a system of functional inequalities whose solution has
exponent 3/7). Known stronger: 0.81 (Applegate–Lagarias), 0.84 (Krasikov–Lagarias 2003). -/
def T016_statement : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ x : ℕ,
    x ^ 3 ≤ C * (Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ Reaches T n 1}) ^ 7

end Collatz.Loop
