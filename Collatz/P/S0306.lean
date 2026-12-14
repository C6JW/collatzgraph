import Collatz.S.S0306

namespace Collatz.P.S0306Aux

open Collatz

def corr (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if T^[k] n % 2 = 0 then corr n k else 3 * corr n k + 2 ^ k

lemma affine (n k : ℕ) :
    2 ^ k * T^[k] n = 3 ^ oddCount T n k * n + corr n k := by
  induction k with
  | zero => simp [corr, oddCount]
  | succ k ih =>
    rw [Function.iterate_succ_apply', oddCount, corr]
    by_cases hp : T^[k] n % 2 = 0
    · have hT : T (T^[k] n) = T^[k] n / 2 := by simp [T, hp]
      have h2 : 2 * (T^[k] n / 2) = T^[k] n := by omega
      simp only [hp, ↓reduceIte, add_zero, hT]
      calc 2 ^ (k + 1) * (T^[k] n / 2)
          = 2 ^ k * (2 * (T^[k] n / 2)) := by ring
        _ = 2 ^ k * T^[k] n := by rw [h2]
        _ = 3 ^ oddCount T n k * n + corr n k := ih
    · have hp1 : T^[k] n % 2 = 1 := by omega
      have hT : T (T^[k] n) = (3 * T^[k] n + 1) / 2 := by simp [T, hp]
      have h2 : 2 * ((3 * T^[k] n + 1) / 2) = 3 * T^[k] n + 1 := by omega
      simp only [hp, ↓reduceIte, hp1, hT]
      calc 2 ^ (k + 1) * ((3 * T^[k] n + 1) / 2)
          = 2 ^ k * (2 * ((3 * T^[k] n + 1) / 2)) := by ring
        _ = 2 ^ k * (3 * T^[k] n + 1) := by rw [h2]
        _ = 3 * (2 ^ k * T^[k] n) + 2 ^ k := by ring
        _ = 3 * (3 ^ oddCount T n k * n + corr n k) + 2 ^ k := by rw [ih]
        _ = 3 ^ (oddCount T n k + 1) * n + (3 * corr n k + 2 ^ k) := by ring

lemma corr_bound (n k : ℕ) (h : ∀ j, j < k → 2 ^ j ≤ 3 ^ oddCount T n j) :
    3 * corr n k ≤ oddCount T n k * 3 ^ oddCount T n k := by
  induction k with
  | zero => simp [corr, oddCount]
  | succ k ih =>
    have ih' := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rw [oddCount, corr]
    by_cases hp : T^[k] n % 2 = 0
    · simp only [hp, ↓reduceIte, add_zero]
      exact ih'
    · have hp1 : T^[k] n % 2 = 1 := by omega
      have hk := h k (Nat.lt_succ_self k)
      simp only [hp, ↓reduceIte, hp1]
      calc 3 * (3 * corr n k + 2 ^ k)
          = 3 * (3 * corr n k) + 3 * 2 ^ k := by ring
        _ ≤ 3 * (oddCount T n k * 3 ^ oddCount T n k) + 3 * 3 ^ oddCount T n k := by
            omega
        _ = (oddCount T n k + 1) * 3 ^ (oddCount T n k + 1) := by ring

lemma four_mul_lt_three_mul {a k : ℕ} (h : 3 ^ a < 2 ^ k) : 4 * a < 3 * k := by
  by_contra hle
  push_neg at hle
  have h1 : (2 ^ k) ^ 3 ≤ (3 ^ a) ^ 3 := by
    calc (2 ^ k) ^ 3 = 2 ^ (3 * k) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (4 * a) := Nat.pow_le_pow_right (by norm_num) hle
      _ = (2 ^ 4) ^ a := by rw [pow_mul]
      _ ≤ (3 ^ 3) ^ a := Nat.pow_le_pow_left (by norm_num) a
      _ = (3 ^ a) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have h2 : (3 ^ a) ^ 3 < (2 ^ k) ^ 3 := Nat.pow_lt_pow_left h (by norm_num)
  omega

end Collatz.P.S0306Aux

theorem Collatz.P.S0306 : Collatz.S.S0306 := by
  intro n k hcross hprev
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    simp [Collatz.oddCount] at hcross
  have haff := Collatz.P.S0306Aux.affine n k
  have h2k_pos : 0 < 2 ^ k := by positivity
  constructor
  · have hkm1 : 2 ^ (k - 1) ≤ 3 ^ Collatz.oddCount Collatz.T n (k - 1) :=
      hprev (k - 1) (by omega)
    have hmono : Collatz.oddCount Collatz.T n (k - 1) ≤ Collatz.oddCount Collatz.T n k := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_rhs => rw [hk_eq, Collatz.oddCount]
      omega
    have hpow : 2 ^ (k - 1) ≤ 3 ^ Collatz.oddCount Collatz.T n k :=
      hkm1.trans (Nat.pow_le_pow_right (by norm_num) hmono)
    have h2k_le : 2 ^ k ≤ 2 * 3 ^ Collatz.oddCount Collatz.T n k := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, pow_succ]
      omega
    have hmul : 2 ^ k * n ≤ 2 ^ k * (2 * Collatz.T^[k] n) := by
      calc 2 ^ k * n
          ≤ 2 * 3 ^ Collatz.oddCount Collatz.T n k * n := Nat.mul_le_mul_right n h2k_le
        _ = 2 * (3 ^ Collatz.oddCount Collatz.T n k * n) := by ring
        _ ≤ 2 * (3 ^ Collatz.oddCount Collatz.T n k * n + Collatz.P.S0306Aux.corr n k) := by omega
        _ = 2 * (2 ^ k * Collatz.T^[k] n) := by rw [← haff]
        _ = 2 ^ k * (2 * Collatz.T^[k] n) := by ring
    exact Nat.le_of_mul_le_mul_left hmul h2k_pos
  · have hcb := Collatz.P.S0306Aux.corr_bound n k hprev
    have h4a := Collatz.P.S0306Aux.four_mul_lt_three_mul hcross
    have hcorr_lt : 4 * Collatz.P.S0306Aux.corr n k < k * 2 ^ k := by
      have h12 : 12 * Collatz.P.S0306Aux.corr n k < 3 * (k * 2 ^ k) := by
        calc 12 * Collatz.P.S0306Aux.corr n k
            = 4 * (3 * Collatz.P.S0306Aux.corr n k) := by ring
          _ ≤ 4 * (Collatz.oddCount Collatz.T n k * 3 ^ Collatz.oddCount Collatz.T n k) := by omega
          _ = (4 * Collatz.oddCount Collatz.T n k) * 3 ^ Collatz.oddCount Collatz.T n k := by ring
          _ ≤ (4 * Collatz.oddCount Collatz.T n k) * 2 ^ k :=
              Nat.mul_le_mul_left _ (Nat.le_of_lt hcross)
          _ < (3 * k) * 2 ^ k := Nat.mul_lt_mul_of_pos_right h4a h2k_pos
          _ = 3 * (k * 2 ^ k) := by ring
      omega
    have hmul : 2 ^ k * (4 * Collatz.T^[k] n) < 2 ^ k * (4 * n + k) := by
      calc 2 ^ k * (4 * Collatz.T^[k] n)
          = 4 * (2 ^ k * Collatz.T^[k] n) := by ring
        _ = 4 * (3 ^ Collatz.oddCount Collatz.T n k * n + Collatz.P.S0306Aux.corr n k) := by rw [haff]
        _ = 4 * (3 ^ Collatz.oddCount Collatz.T n k * n) + 4 * Collatz.P.S0306Aux.corr n k := by ring
        _ ≤ 4 * (2 ^ k * n) + 4 * Collatz.P.S0306Aux.corr n k := by
            have := Nat.mul_le_mul_right n (Nat.le_of_lt hcross)
            omega
        _ < 4 * (2 ^ k * n) + k * 2 ^ k := by omega
        _ = 2 ^ k * (4 * n + k) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
