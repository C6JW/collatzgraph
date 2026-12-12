import Collatz.S.S0216

namespace Collatz.P

theorem S0216 : Collatz.S.S0216 := by
  intro h214
  refine ⟨8, ?_⟩
  intro n k hn hlt hmin
  have h1 := h214 n k (by omega) hlt (hmin k le_rfl)
  have h2 : 1 ≤ Nat.log 2 k + 1 := by omega
  calc
    k ≤ 8 * (((Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1) := h1
    _ = 8 * (((Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1) * 1 := (Nat.mul_one _).symm
    _ ≤ 8 * (((Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1) * (Nat.log 2 k + 1) :=
      Nat.mul_le_mul_left _ h2

end Collatz.P
