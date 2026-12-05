import Collatz.Defs
import Mathlib.Data.Set.Card

namespace Collatz.Loop

/-- T011 (IMPORT, Crandall 1978 / Sander 1990 tree search). Polynomially many integers
reach 1: `#{n ≤ x : n reaches 1} ≥ (x/C)^(1/5)`. (Known: exponent 0.25 by Sander's tree
search, 0.84 by Krasikov–Lagarias.) Route: the odd backward tree from 5; an odd `m ≢ 0 mod 3`
has odd preimages `(2^j m − 1)/3`, and among three consecutive admissible `j` exactly one
preimage is `≡ 0 mod 3`; two live children of size `< 22 m` give `≥ 2^d` nodes below
`5 · 22^d`, and `log 2 / log 22 > 1/5`. -/
def T011_statement : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ x : ℕ,
    x ≤ C * (Set.ncard {n : ℕ | 0 < n ∧ n ≤ x ∧ Reaches T n 1}) ^ 5

end Collatz.Loop
