import Mathlib.Data.List.Basic
import Mathlib.Logic.Function.Iterate

/-!
De Mol's 2-tag system for the Collatz map (L. De Mol, "Tag systems and Collatz-like functions",
Theoret. Comput. Sci. 390 (2008) 92–101): alphabet `{a, b, c}`, deletion number 2,
productions `a → bc`, `b → a`, `c → aaa`.
A step reads the first symbol, deletes the first two symbols and appends the production of the
symbol read. The system halts on words of length `< 2` (here: a halted word is a fixed point).
Starting from `a^n` (`n ≥ 2`) the run passes through `a^(T n)`.
-/

namespace Collatz.D.DeMolTag

/-- Alphabet of the tag system. -/
inductive Sym
  | a | b | c
  deriving DecidableEq, Repr

open Sym

/-- Productions. -/
def prod : Sym → List Sym
  | a => [b, c]
  | b => [a]
  | c => [a, a, a]

/-- One step of the 2-tag system; words of length `< 2` are halted and left unchanged. -/
def step : List Sym → List Sym
  | x :: _ :: rest => rest ++ prod x
  | w => w

/-- The run started from `w` halts: some iterate has length `< 2`. -/
def Halts (w : List Sym) : Prop := ∃ k : ℕ, (step^[k] w).length < 2

end Collatz.D.DeMolTag
