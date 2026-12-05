import Collatz.Known.Defs.Stopping

namespace Collatz.Loop

/-- T006 (IMPORT, Terras 1976 / Everett 1977, exponential form). Exponentially few residue
classes mod `2^k` keep coefficient `3^a/2^k ≥ 1` after `k` steps:
`#coeffBad k ≤ 2^k · (15/16)^(k/2)`, stated without roots as `4^k · #² ≤ 15^k`.
(Route: by T002 the count equals `Σ_{i : 2^k ≤ 3^i} C(k,i)`; then Chernoff with weight
`√3^i/√2^k` gives `≤ (1+√3)^k/√2^k`, and `(1+√3)²/2 = 2+√3 < 15/4`.) -/
def T006_statement : Prop :=
  ∀ k : ℕ, 4 ^ k * (coeffBad k).card ^ 2 ≤ 15 ^ k

end Collatz.Loop
