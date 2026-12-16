import Collatz.Defs
import Collatz.D.CarryLessGeneral

/-!
Stretch maps for carry-less Collatz worlds (`Collatz.D.CarryLessGeneral.CLG m`).
Bits of a natural number are read as a polynomial over GF(2).
* `spread k g` is the substitution `g(x) ↦ g(x^k)`: bit `i` of `g` moves to bit `k*i`.
* `clPow m j` is the carry-less power `m^j`.
* `stretchMul m k` is `Σ_{j<k} m^(k-1-j) x^j = (m^k + x^k)/(m + x)` over GF(2),
  defined by `S_0 = 0`, `S_{j+1} = m·S_j + x^j`.
-/

namespace Collatz.D.StretchCL

open Collatz.D.CarryLessGeneral

/-- Fuel-bounded substitution `x ↦ x^k`: bit `i` of `g` goes to bit `k*i`. -/
def spreadAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, k, g => g % 2 + 2 ^ k * spreadAux f k (g / 2)

/-- `spread k g = g(x^k)` in GF(2)[x] (the fuel `g` exceeds the bit length of `g`). -/
def spread (k g : ℕ) : ℕ := spreadAux g k g

/-- Carry-less power `m^j` in GF(2)[x]. -/
def clPow (m j : ℕ) : ℕ := (clMulG m)^[j] 1

/-- `stretchMul m k = Σ_{j<k} m^(k-1-j) x^j` in GF(2)[x]. -/
def stretchMul (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => clMulG m (stretchMul m j) ^^^ 2 ^ j

end Collatz.D.StretchCL
