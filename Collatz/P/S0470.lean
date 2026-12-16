import Collatz.S.S0470

namespace Collatz.P

open Collatz BigOperators

theorem S0470 : Collatz.S.S0470 := by
  rintro ⟨c, hc, h467⟩ h130 n hn
  constructor
  · intro hunb N
    have hle := ((h467 n hn).1.mp hunb) N
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcn : 0 < c * (n : ℝ) := mul_pos hc hnpos
    linarith
  · intro hlt
    exact (h130 n hn).mpr ⟨4 * (n : ℝ) - 1, fun N => le_of_lt (hlt N)⟩

end Collatz.P
