import Mathlib.Data.List.Basic

/-!
The mixed binary–ternary string rewriting system `𝒯` of Yolcu, Aaronson and Heule
("An automated approach to the Collatz conjecture", CADE 2021 / J. Automated Reasoning 2023,
arXiv:2105.14697, Section 3.2).

Symbols act on a number `x` read left to right:
`L` (⊲, start marker) : x ↦ 1,  `f` : x ↦ 2x,  `t` : x ↦ 2x+1,
`d0` : x ↦ 3x,  `d1` : x ↦ 3x+1,  `d2` : x ↦ 3x+2,  `R` (⊳, end marker) : x ↦ x.
So `n ≥ 1` is encoded as `L` followed by the binary digits of `n` after the leading 1
(`f` = 0, `t` = 1), followed by `R`; the number 1 is `[L, R]`.

Rules (11 in total):
* auxiliary `𝒜` (move a binary digit right past a ternary digit, value-preserving):
  `f0 → 0f, f1 → 0t, f2 → 1f, t0 → 1t, t1 → 2f, t2 → 2t`;
* auxiliary `ℬ` (convert the leading ternary digit, value-preserving):
  `⊲0 → ⊲t, ⊲1 → ⊲ff, ⊲2 → ⊲ft`;
* dynamic `𝒟` (one step of `T`): `f⊳ → ⊳` (n ↦ n/2), `t⊳ → 2⊳` (n ↦ (3n+1)/2).
-/

namespace Collatz.D.MixedSRS

/-- Alphabet of the mixed binary–ternary system. -/
inductive Sym
  | f | t | d0 | d1 | d2 | L | R
  deriving DecidableEq, Repr

open Sym

/-- Auxiliary rules `𝒜`. -/
def rulesA : List (List Sym × List Sym) :=
  [([f, d0], [d0, f]), ([f, d1], [d0, t]), ([f, d2], [d1, f]),
   ([t, d0], [d1, t]), ([t, d1], [d2, f]), ([t, d2], [d2, t])]

/-- Auxiliary rules `ℬ`. -/
def rulesB : List (List Sym × List Sym) :=
  [([L, d0], [L, t]), ([L, d1], [L, f, f]), ([L, d2], [L, f, t])]

/-- Dynamic rules `𝒟` (simulate one step of `Collatz.T`). -/
def rulesD : List (List Sym × List Sym) :=
  [([f, R], [R]), ([t, R], [d2, R])]

/-- The full system `𝒯 = 𝒜 ∪ ℬ ∪ 𝒟`. -/
def rulesAll : List (List Sym × List Sym) := rulesA ++ rulesB ++ rulesD

/-- One rewrite step with a rule from `rules`, applied anywhere in the string. -/
def Step (rules : List (List Sym × List Sym)) (s s' : List Sym) : Prop :=
  ∃ x y : List Sym, ∃ lr ∈ rules, s = x ++ lr.1 ++ y ∧ s' = x ++ lr.2 ++ y

/-- A rewriting system is terminating: there is no infinite rewrite sequence
starting from any string. -/
def Terminating (rules : List (List Sym × List Sym)) : Prop :=
  ¬ ∃ seq : ℕ → List Sym, ∀ i, Step rules (seq i) (seq (i + 1))

end Collatz.D.MixedSRS
