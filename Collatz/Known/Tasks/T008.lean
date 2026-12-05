import Collatz.Known.Defs.Word
import Collatz.Known.Defs.Dichotomy

namespace Collatz.Loop

/-- T008 (IMPORT + TRANSLATE, Böhm–Sontacchi 1978, converse of T003). (1) Any natural `x`
solving `x · (2^p − 3^a) = wordCorr v p` for a 0/1 word `v` with `a` ones and `3^a < 2^p`
really follows the word: its first `p` parities are `v` and `T^p x = x`. (2) Hence "no
nontrivial cycle" is a pure divisibility statement about words, with no dynamics left. -/
def T008_statement : Prop :=
  (∀ (v : ℕ → ℕ) (p x : ℕ), (∀ i, v i < 2) → 3 ^ wordOnes v p < 2 ^ p →
      x * (2 ^ p - 3 ^ wordOnes v p) = wordCorr v p →
      (∀ i, i < p → T^[i] x % 2 = v i) ∧ T^[p] x = x) ∧
  (NoNontrivialCycle ↔
    ∀ (v : ℕ → ℕ) (p x : ℕ), (∀ i, v i < 2) → 3 ^ wordOnes v p < 2 ^ p →
      x * (2 ^ p - 3 ^ wordOnes v p) = wordCorr v p → x ≤ 2)

end Collatz.Loop
