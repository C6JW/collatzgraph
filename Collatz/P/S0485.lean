import Collatz.S.S0485

namespace Collatz.P

open Collatz

theorem S0485 : Collatz.S.S0485 := by
  intro h0024 h0346 h0093
  refine ⟨50, ?_⟩
  intro Y K hwin n hn2 hnY
  classical
  have hex : ∃ k : ℕ, 3 ^ (oddCount T n k) < 2 ^ k := by
    by_contra hno
    have hinf : ∀ k : ℕ, 2 ^ k ≤ 3 ^ (oddCount T n k) := by
      intro k
      by_contra hlt
      exact hno ⟨k, by omega⟩
    have hunb := h0093 n hn2 hinf
    obtain ⟨i, hi_gt, hi_lt, hi_inf⟩ := h0346 n (by omega) hunb Y hnY
    obtain ⟨k, _, hk_lt⟩ := hwin (T^[i] n) hi_gt hi_lt
    have := hi_inf k
    omega
  let k0 := Nat.find hex
  have hk0_lt : 3 ^ (oddCount T n k0) < 2 ^ k0 := Nat.find_spec hex
  have hk0_min : ∀ j : ℕ, j < k0 → 2 ^ j ≤ 3 ^ (oddCount T n j) := by
    intro j hj
    have hnot := Nat.find_min hex hj
    omega
  have h2k0 : 2 ^ k0 ≤ n ^ 50 := h0024 n k0 hn2 hk0_lt hk0_min
  have hY_lt : Y < 2 ^ (Nat.log 2 Y + 1) := Nat.lt_pow_succ_log_self (by decide) Y
  have hn_lt : n < 2 ^ (Nat.log 2 Y + 1) := lt_of_le_of_lt hnY hY_lt
  have hpow : 2 ^ k0 < 2 ^ (50 * (Nat.log 2 Y + 1)) := by
    calc
      2 ^ k0 ≤ n ^ 50 := h2k0
      _ < (2 ^ (Nat.log 2 Y + 1)) ^ 50 := Nat.pow_lt_pow_left hn_lt (by decide)
      _ = 2 ^ (50 * (Nat.log 2 Y + 1)) := by rw [← pow_mul, mul_comm]
  have hk0_bound : k0 < 50 * (Nat.log 2 Y + 1) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  exact ⟨k0, by omega, hk0_lt⟩

end Collatz.P
