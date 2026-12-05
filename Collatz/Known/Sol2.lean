import Collatz.Known.Statements

/-! Unit 2: stopping time at most k depends only on the residue mod 2^k. -/

namespace Collatz

theorem two_T_even {y : ℕ} (h : y % 2 = 0) : 2 * T y = y := by
  unfold T
  rw [if_pos h]
  omega

theorem two_T_odd {y : ℕ} (h : y % 2 = 1) : 2 * T y = 3 * y + 1 := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem T_add_even {y : ℕ} (h : y % 2 = 0) (b : ℕ) : T (y + 2 * b) = T y + b := by
  unfold T
  rw [if_pos h, if_pos (by omega)]
  omega

theorem T_add_odd {y : ℕ} (h : y % 2 = 1) (b : ℕ) : T (y + 2 * b) = T y + 3 * b := by
  unfold T
  rw [if_neg (by omega), if_neg (by omega)]
  omega

theorem oddCount_succ_even {x j : ℕ} (h : T^[j] x % 2 = 0) :
    oddCount T x (j + 1) = oddCount T x j := by
  simp [oddCount, h]

theorem oddCount_succ_odd {x j : ℕ} (h : T^[j] x % 2 = 1) :
    oddCount T x (j + 1) = oddCount T x j + 1 := by
  simp [oddCount, h]

/-- Affine dependence of `T^[j]` on the residue class mod `2^j`. -/
theorem iter_add_pow (n : ℕ) : ∀ j a : ℕ,
    T^[j] (n + 2 ^ j * a) = T^[j] n + 3 ^ (oddCount T n j) * a := by
  intro j
  induction j with
  | zero => intro a; simp [oddCount]
  | succ j ih =>
    intro a
    have e : n + 2 ^ (j + 1) * a = n + 2 ^ j * (2 * a) := by ring
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, ih (2 * a)]
    have e2 : 3 ^ (oddCount T n j) * (2 * a) = 2 * (3 ^ (oddCount T n j) * a) := by ring
    rw [e2]
    rcases Nat.mod_two_eq_zero_or_one (T^[j] n) with h | h
    · rw [T_add_even h, oddCount_succ_even h]
    · rw [T_add_odd h, oddCount_succ_odd h]
      ring

/-- Lower bound: each odd step multiplies by at least 3/2, each even step by 1/2. -/
theorem pow_oddCount_mul_le (x : ℕ) : ∀ j : ℕ,
    3 ^ (oddCount T x j) * x ≤ 2 ^ j * T^[j] x := by
  intro j
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases Nat.mod_two_eq_zero_or_one (T^[j] x) with h | h
    · rw [oddCount_succ_even h]
      calc 3 ^ (oddCount T x j) * x ≤ 2 ^ j * T^[j] x := ih
        _ = 2 ^ j * (2 * T (T^[j] x)) := by rw [two_T_even h]
        _ = 2 ^ (j + 1) * T (T^[j] x) := by ring
    · rw [oddCount_succ_odd h]
      calc 3 ^ (oddCount T x j + 1) * x = 3 * (3 ^ (oddCount T x j) * x) := by ring
        _ ≤ 3 * (2 ^ j * T^[j] x) := Nat.mul_le_mul_left _ ih
        _ ≤ 2 ^ j * (3 * T^[j] x + 1) := by nlinarith [Nat.zero_le (2 ^ j)]
        _ = 2 ^ j * (2 * T (T^[j] x)) := by rw [two_T_odd h]
        _ = 2 ^ (j + 1) * T (T^[j] x) := by ring

theorem STOP_05 : STOP_05_statement := by
  intro n m k hmod hle hlt
  have hdvd : 2 ^ k ∣ m - n := (Nat.modEq_iff_dvd' hle).mp hmod
  obtain ⟨a, ha⟩ := hdvd
  have hm : m = n + 2 ^ k * a := by omega
  have hlow := pow_oddCount_mul_le n k
  have hn : 0 < n := by omega
  have h3 : 3 ^ (oddCount T n k) < 2 ^ k := by
    have : 3 ^ (oddCount T n k) * n < 2 ^ k * n :=
      lt_of_le_of_lt hlow (Nat.mul_lt_mul_of_pos_left hlt (by positivity))
    exact Nat.lt_of_mul_lt_mul_right this
  have h4 : 3 ^ (oddCount T n k) * a ≤ 2 ^ k * a := Nat.mul_le_mul_right a h3.le
  rw [hm, iter_add_pow]
  omega

end Collatz
