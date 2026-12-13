import Collatz.S.S0245

namespace Collatz.P

private lemma two_mul_T_ge (x : ℕ) : x ≤ 2 * T x := by
  by_cases h : x % 2 = 0
  · simp only [T, h, ↓reduceIte]; omega
  · simp only [T, h, ↓reduceIte]; omega

private lemma T_le_two_mul (x : ℕ) (hx : 0 < x) : T x ≤ 2 * x := by
  by_cases h : x % 2 = 0
  · simp only [T, h, ↓reduceIte]; omega
  · simp only [T, h, ↓reduceIte]; omega

private lemma iter_pos'' {x : ℕ} (hx : 0 < x) (k : ℕ) : 0 < T^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : T^[k] x % 2 = 0
    · simp only [T, h, ↓reduceIte]; omega
    · simp only [T, h, ↓reduceIte]; omega

private lemma le_two_pow_mul_iter (y k : ℕ) : y ≤ 2 ^ k * T^[k] y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc
      y ≤ 2 ^ k * T^[k] y := ih
      _ ≤ 2 ^ k * (2 * T (T^[k] y)) := Nat.mul_le_mul_left _ (two_mul_T_ge _)
      _ = 2 ^ k * 2 * T (T^[k] y) := by ring

private lemma iter_le_two_pow_mul {z : ℕ} (hz : 0 < z) (k : ℕ) : T^[k] z ≤ 2 ^ k * z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    calc
      T (T^[k] z) ≤ 2 * T^[k] z := T_le_two_mul _ (iter_pos'' hz k)
      _ ≤ 2 * (2 ^ k * z) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ k * 2 * z := by ring

theorem S0245 : Collatz.S.S0245 := by
  intro h133 h134 y j hy hj hlo hhi
  have hex : ∃ i, i < j ∧ T^[i] y < j ^ 16 := by
    by_cases hle : y ≤ T^[j] y
    · obtain ⟨i, hij, _, hsmall⟩ := h133 y j hy hj hle hhi
      refine ⟨i, hij, lt_of_lt_of_le hsmall ?_⟩
      exact Nat.pow_le_pow_right (by omega) (by omega)
    · obtain ⟨i, hij, _, hsmall⟩ := h134 y j hy hj (by omega) hlo
      exact ⟨i, hij, hsmall⟩
  obtain ⟨i, hij, hsmall⟩ := hex
  set z := T^[i] y with hz_def
  have hz_pos : 0 < z := iter_pos'' hy i
  have hy_le : y ≤ 2 ^ i * z := le_two_pow_mul_iter y i
  have hTj_le : T^[j] y ≤ 2 ^ (j - i) * z := by
    have heq : T^[j] y = T^[j - i] z := by
      rw [hz_def, ← Function.iterate_add_apply, show j - i + i = j by omega]
    rw [heq]
    exact iter_le_two_pow_mul hz_pos (j - i)
  have hj15_ge : 2 ≤ j ^ 15 := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ j ^ 1 := Nat.pow_le_pow_left hj 1
      _ ≤ j ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
  have hy_lt_2Tj : y < 2 * T^[j] y := by
    have hhalf : j ^ 15 ≤ 2 * (j ^ 15 - 1) := by omega
    have hmul : j ^ 15 * y < j ^ 15 * (2 * T^[j] y) := by
      calc
        j ^ 15 * y ≤ 2 * (j ^ 15 - 1) * y := Nat.mul_le_mul_right y hhalf
        _ = 2 * ((j ^ 15 - 1) * y) := by ring
        _ < 2 * (j ^ 15 * T^[j] y) := Nat.mul_lt_mul_of_pos_left hlo (by omega)
        _ = j ^ 15 * (2 * T^[j] y) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hprod : y * T^[j] y < 2 ^ j * j ^ 32 := by
    have hz2 : z * z < j ^ 32 := by
      calc
        z * z < j ^ 16 * j ^ 16 := Nat.mul_lt_mul'' hsmall hsmall
        _ = j ^ 32 := by rw [← pow_add]
    calc
      y * T^[j] y ≤ (2 ^ i * z) * (2 ^ (j - i) * z) := Nat.mul_le_mul hy_le hTj_le
      _ = 2 ^ (i + (j - i)) * (z * z) := by rw [pow_add]; ring
      _ = 2 ^ j * (z * z) := by rw [show i + (j - i) = j by omega]
      _ < 2 ^ j * j ^ 32 := Nat.mul_lt_mul_of_pos_left hz2 (by positivity)
  calc
    y ^ 2 = y * y := sq y
    _ < y * (2 * T^[j] y) := Nat.mul_lt_mul_of_pos_left hy_lt_2Tj hy
    _ = 2 * (y * T^[j] y) := by ring
    _ < 2 * (2 ^ j * j ^ 32) := Nat.mul_lt_mul_of_pos_left hprod (by omega)
    _ = 2 ^ (j + 1) * j ^ 32 := by rw [pow_succ]; ring

end Collatz.P
