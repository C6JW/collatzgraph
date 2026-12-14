import Collatz.S.S0344
import Collatz.P.S0070

namespace Collatz.P

private lemma oddCount_add_local (n a : ℕ) :
    ∀ b : ℕ, oddCount T n (a + b) = oddCount T n a + oddCount T (T^[a] n) b
  | 0 => by simp [oddCount]
  | b + 1 => by
    rw [← add_assoc, oddCount, oddCount, oddCount_add_local n a b,
      add_comm a b, Function.iterate_add_apply]
    ring

private lemma T_step_even {y : ℕ} (hpar : y % 2 = 0) : T y + 1 ≤ y + 1 := by
  unfold T
  split <;> omega

private lemma T_step_odd {y : ℕ} (hpar : y % 2 ≠ 0) : 2 * (T y + 1) = 3 * (y + 1) := by
  unfold T
  split <;> omega

private lemma growth_oddCount (x : ℕ) :
    ∀ d : ℕ, 2 ^ (oddCount T x d) * (T^[d] x + 1) ≤ 3 ^ (oddCount T x d) * (x + 1)
  | 0 => by simp [oddCount]
  | d + 1 => by
    have ih := growth_oddCount x d
    rw [Function.iterate_succ_apply', oddCount]
    by_cases hpar : T^[d] x % 2 = 0
    · rw [hpar, add_zero]
      exact le_trans (Nat.mul_le_mul_left _ (T_step_even hpar)) ih
    · have hodd : T^[d] x % 2 = 1 := by omega
      rw [hodd, pow_succ, pow_succ]
      have hstep := T_step_odd hpar
      calc
        2 ^ oddCount T x d * 2 * (T (T^[d] x) + 1)
            = 2 ^ oddCount T x d * (2 * (T (T^[d] x) + 1)) := by ring
        _ = 3 * (2 ^ oddCount T x d * (T^[d] x + 1)) := by rw [hstep]; ring
        _ ≤ 3 * (3 ^ oddCount T x d * (x + 1)) := Nat.mul_le_mul_left 3 ih
        _ = 3 ^ oddCount T x d * 3 * (x + 1) := by ring

private lemma pow_three_1000_le_two_1585 : (3 : ℕ) ^ 1000 ≤ 2 ^ 1585 := by
  have h200 : (3 : ℕ) ^ 200 ≤ 2 ^ 317 := by
    have h1 : (3 ^ 100 : ℕ) ^ 2 ≤ 2 * (2 ^ 158 : ℕ) ^ 2 := by norm_num
    have hL : (3 ^ 100 : ℕ) ^ 2 = 3 ^ 200 := by rw [← pow_mul]
    have hR : 2 * (2 ^ 158 : ℕ) ^ 2 = 2 ^ 317 := by
      rw [← pow_mul, ← pow_succ']
    omega
  calc
    (3 : ℕ) ^ 1000 = (3 ^ 200) ^ 5 := by rw [← pow_mul]
    _ ≤ (2 ^ 317) ^ 5 := Nat.pow_le_pow_left h200 5
    _ = 2 ^ 1585 := by rw [← pow_mul]

theorem S0344 : Collatz.S.S0344 := by
  intro n j hn h3q hle
  obtain ⟨i, hij, _hodd, hlt⟩ := Collatz.P.S0070 n j hn h3q hle
  set x := T^[i] n
  set d := j - i
  have hjd : i + d = j := Nat.add_sub_of_le (Nat.le_of_lt hij)
  have hTdx : T^[d] x = T^[j] n := by
    dsimp [x]
    rw [← Function.iterate_add_apply, add_comm, hjd]
  set r := oddCount T x d
  have hrq : r ≤ oddCount T n j := by
    have hadd : oddCount T n j = oddCount T n i + oddCount T (T^[i] n) d := by
      rw [← hjd, oddCount_add_local]
    dsimp [r, x]
    omega
  have hgrow : 2 ^ r * n < 3 ^ r * j ^ 15 := by
    have h1 : 2 ^ r * (T^[d] x + 1) ≤ 3 ^ r * (x + 1) := growth_oddCount x d
    have h2 : n < T^[d] x + 1 := by rw [hTdx]; omega
    have h3 : 2 ^ r * n < 2 ^ r * (T^[d] x + 1) :=
      Nat.mul_lt_mul_of_pos_left h2 (Nat.pos_of_ne_zero (by positivity))
    have h4 : x + 1 ≤ j ^ 15 := Nat.succ_le_of_lt hlt
    exact lt_of_lt_of_le h3 (le_trans h1 (Nat.mul_le_mul_left _ h4))
  have hpow : (2 ^ r * n) ^ 1585 < (3 ^ r * j ^ 15) ^ 1585 :=
    Nat.pow_lt_pow_left hgrow (by decide)
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hpow
  have h3r : 3 ^ (r * 1585) ≤ 2 ^ (r * 1585) * 2 ^ (585 * j) := by
    have ha : (3 ^ 1000) ^ r ≤ (2 ^ 1585) ^ r :=
      Nat.pow_le_pow_left pow_three_1000_le_two_1585 r
    have h3rq : 3 ^ r ≤ 2 ^ j :=
      le_trans (Nat.pow_le_pow_right (by decide) hrq) (Nat.le_of_lt h3q)
    have hb : (3 ^ r) ^ 585 ≤ (2 ^ j) ^ 585 := Nat.pow_le_pow_left h3rq 585
    calc
      3 ^ (r * 1585) = (3 ^ 1000) ^ r * (3 ^ r) ^ 585 := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1; ring
      _ ≤ (2 ^ 1585) ^ r * (2 ^ j) ^ 585 := Nat.mul_le_mul ha hb
      _ = 2 ^ (r * 1585) * 2 ^ (585 * j) := by
        rw [← pow_mul, ← pow_mul]
        congr 1 <;> ring
  have hfinal : 2 ^ (r * 1585) * n ^ 1585 < 2 ^ (r * 1585) * (2 ^ (585 * j) * j ^ 23775) := by
    calc
      2 ^ (r * 1585) * n ^ 1585 < 3 ^ (r * 1585) * j ^ (15 * 1585) := hpow
      _ ≤ (2 ^ (r * 1585) * 2 ^ (585 * j)) * j ^ (15 * 1585) :=
        Nat.mul_le_mul_right _ h3r
      _ = 2 ^ (r * 1585) * (2 ^ (585 * j) * j ^ 23775) := by
        rw [mul_assoc]
  exact Nat.lt_of_mul_lt_mul_left hfinal

end Collatz.P
