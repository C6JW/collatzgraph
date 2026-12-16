import Collatz.S.S0475

namespace Collatz.P

open Collatz

theorem S0475 : Collatz.S.S0475 := by
  rintro ⟨C, h472⟩ h0008
  refine ⟨C + 15, ?_⟩
  intro n k hn hlt hge
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    subst h0
    simp [oddCount] at hlt
  have hnk : n < k ^ 15 := by
    by_contra hbig
    have hbig' : k ^ 15 ≤ n := by omega
    obtain ⟨j, hj, hdrop⟩ := h0008 n k hn hk1 hbig' hlt
    have := hge j hj
    omega
  have hlog_bound : Nat.log 2 n ≤ 15 * (Nat.log 2 k + 1) := by
    have hk_lt : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by decide) k
    have hpow : k ^ 15 < 2 ^ (15 * (Nat.log 2 k + 1)) := by
      calc
        k ^ 15 < (2 ^ (Nat.log 2 k + 1)) ^ 15 := Nat.pow_lt_pow_left hk_lt (by decide)
        _ = 2 ^ (15 * (Nat.log 2 k + 1)) := by rw [← pow_mul, mul_comm]
    have hn_lt : n < 2 ^ (15 * (Nat.log 2 k + 1)) := hnk.trans hpow
    have hlt_log : Nat.log 2 n < 15 * (Nat.log 2 k + 1) :=
      Nat.log_lt_of_lt_pow (by omega) hn_lt
    omega
  have h472_nk := h472 n k (by omega)
  set m : ℕ :=
    ((Finset.range k).filter
      (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card
  have h15 : 15 * (Nat.log 2 k + 1) ≤ 15 * (m + 1) * (Nat.log 2 k + 1) := by
    have : 15 ≤ 15 * (m + 1) := Nat.le_mul_of_pos_right 15 (Nat.succ_pos m)
    exact Nat.mul_le_mul_right _ this
  calc
    k ≤ Nat.log 2 n + C * (m + 1) * (Nat.log 2 k + 1) := h472_nk
    _ ≤ 15 * (m + 1) * (Nat.log 2 k + 1) + C * (m + 1) * (Nat.log 2 k + 1) := by omega
    _ = (C + 15) * (m + 1) * (Nat.log 2 k + 1) := by ring

end Collatz.P
