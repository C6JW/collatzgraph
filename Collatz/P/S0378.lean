import Collatz.S.S0378

theorem Collatz.P.S0378 : Collatz.S.S0378 := by
  intro h377 n k hn hdist hgt1
  have h := h377 n k hn hdist hgt1
  have hconst : 2 ^ 61 < 2 * (993 * 3 ^ 32) := by decide
  have hpos : 0 < n * 3 ^ (oddCount T n k) :=
    Nat.mul_pos hn (Nat.pow_pos (by decide : 0 < 3))
  have hmul : 2 ^ 61 * (n * 3 ^ (oddCount T n k)) <
      (2 * (993 * 3 ^ 32)) * (n * 3 ^ (oddCount T n k)) :=
    Nat.mul_lt_mul_of_pos_right hconst hpos
  have hlt : 2 ^ k * T^[k] n * (993 * 3 ^ 32) <
      (2 * n * 3 ^ (oddCount T n k)) * (993 * 3 ^ 32) := by
    have h1 : 2 ^ 61 * n * 3 ^ (oddCount T n k) = 2 ^ 61 * (n * 3 ^ (oddCount T n k)) :=
      Nat.mul_assoc _ _ _
    have h2 : (2 * (993 * 3 ^ 32)) * (n * 3 ^ (oddCount T n k)) =
        (2 * n * 3 ^ (oddCount T n k)) * (993 * 3 ^ 32) := by
      rw [Nat.mul_assoc 2, Nat.mul_comm (993 * 3 ^ 32), ← Nat.mul_assoc 2, ← Nat.mul_assoc 2]
    exact Nat.lt_of_le_of_lt (h1 ▸ h) (h2 ▸ hmul)
  exact Nat.lt_of_mul_lt_mul_right hlt
