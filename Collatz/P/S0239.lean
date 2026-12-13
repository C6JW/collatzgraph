import Collatz.S.S0239

namespace Collatz.P

theorem S0239 : Collatz.S.S0239 := by
  intro h234 h235 y j hy hj
  by_cases hle : y ≤ T^[j] y
  · left
    have h := h234 y j hy hj hle
    have hmul := Nat.mul_le_mul_left j h
    have hj15 : j * j ^ 14 = j ^ 15 := by rw [← pow_succ']
    have h1 : (j ^ 15 + 1) * y ≤ j * ((j ^ 14 + 1) * y) := by
      rw [← hj15]
      have : j * ((j ^ 14 + 1) * y) = j * j ^ 14 * y + j * y := by ring
      rw [this, Nat.add_mul, Nat.one_mul]
      have : y ≤ j * y := by
        calc y = 1 * y := (Nat.one_mul y).symm
          _ ≤ j * y := Nat.mul_le_mul_right y (by omega)
      omega
    have h2 : j * (j ^ 14 * T^[j] y) = j ^ 15 * T^[j] y := by
      rw [← Nat.mul_assoc, hj15]
    omega
  · right
    exact h235 y j hy hj (by omega)

end Collatz.P
