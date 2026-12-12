import Collatz.S.S0236

namespace Collatz.P

theorem S0236 : Collatz.S.S0236 := by
  intro h233 x p hx hp hper
  by_contra hne
  have hx3 : 3 ≤ x := by omega
  have hper2 : T^[2 * p] x = x := by
    rw [show 2 * p = p + p by omega, Function.iterate_add_apply, hper, hper]
  have h := h233 x (2 * p) hx3 (by omega)
  rw [hper2] at h
  rcases h with h1 | h2
  · have : (2 * p) ^ 15 * x + x ≤ (2 * p) ^ 15 * x := by
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact h1
    omega
  · have hpos : 0 < (2 * p) ^ 15 := Nat.pos_of_ne_zero (by positivity)
    have : (2 * p) ^ 15 * x ≤ (2 * p) ^ 15 * x - x := by
      rw [Nat.sub_mul, Nat.one_mul] at h2
      exact h2
    have hge : x ≤ (2 * p) ^ 15 * x := by
      calc x = 1 * x := (Nat.one_mul x).symm
        _ ≤ (2 * p) ^ 15 * x := Nat.mul_le_mul_right x hpos
    omega

end Collatz.P
