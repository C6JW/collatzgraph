import Collatz.S.S0237

namespace Collatz.P

theorem S0237 : Collatz.S.S0237 := by
  intro h234 x p hx hp hper
  by_contra hne
  have hx3 : 3 ≤ x := by omega
  have hper2 : T^[2 * p] x = x := by
    rw [show 2 * p = p + p by omega, Function.iterate_add_apply, hper, hper]
  have h := h234 x (2 * p) hx3 (by omega) (by rw [hper2])
  rw [hper2, Nat.add_mul, Nat.one_mul] at h
  omega

end Collatz.P
