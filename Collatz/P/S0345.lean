import Collatz.S.S0345

namespace Collatz.P

private lemma s0345_oddCount_add (x a b : ℕ) :
    oddCount T x (a + b) = oddCount T x a + oddCount T (T^[a] x) b := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [oddCount]
    have hcomm : T^[a + b] x = T^[b] (T^[a] x) := by
      rw [Nat.add_comm, Function.iterate_add_apply]
    rw [ih, hcomm, Nat.add_assoc]

private lemma s0345_step_bound (x : ℕ) :
    2 ^ (x % 2) * (T x + 1) ≤ 3 ^ (x % 2) * (x + 1) := by
  unfold T
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] <;> omega

private lemma s0345_iter_bound (x : ℕ) :
    ∀ k : ℕ, 2 ^ oddCount T x k * (T^[k] x + 1) ≤ 3 ^ oddCount T x k * (x + 1)
  | 0 => by simp [oddCount]
  | k + 1 => by
    simp only [oddCount]
    rw [pow_add, pow_add, Function.iterate_succ_apply']
    calc 2 ^ oddCount T x k * 2 ^ (T^[k] x % 2) * (T (T^[k] x) + 1)
        = 2 ^ oddCount T x k * (2 ^ (T^[k] x % 2) * (T (T^[k] x) + 1)) := by ring
      _ ≤ 2 ^ oddCount T x k * (3 ^ (T^[k] x % 2) * (T^[k] x + 1)) :=
          Nat.mul_le_mul_left _ (s0345_step_bound (T^[k] x))
      _ = 3 ^ (T^[k] x % 2) * (2 ^ oddCount T x k * (T^[k] x + 1)) := by ring
      _ ≤ 3 ^ (T^[k] x % 2) * (3 ^ oddCount T x k * (x + 1)) :=
          Nat.mul_le_mul_left _ (s0345_iter_bound x k)
      _ = 3 ^ oddCount T x k * 3 ^ (T^[k] x % 2) * (x + 1) := by ring

private lemma s0345_pow_3_1000 : 3 ^ 1000 ≤ 2 ^ 1585 := by
  have h200 : 3 ^ 200 ≤ 2 ^ 317 := by
    have hsplit : 3 ^ 200 ≤ 2 ^ 159 * 2 ^ 158 := by norm_num
    rwa [← pow_add] at hsplit
  calc 3 ^ 1000 = (3 ^ 200) ^ 5 := by rw [← pow_mul]
    _ ≤ (2 ^ 317) ^ 5 := Nat.pow_le_pow_left h200 5
    _ = 2 ^ 1585 := by rw [← pow_mul]

theorem S0345 : Collatz.S.S0345 := by
  intro h70 _hT003 n j hn h3q hnj
  obtain ⟨i, hij, _hodd, hdip⟩ := h70 n j hn h3q hnj
  set q := oddCount T n j
  set m := T^[i] n
  set k := j - i
  set q2 := oddCount T m k
  have hik : i + k = j := Nat.add_sub_of_le (Nat.le_of_lt hij)
  have hq2_le : q2 ≤ q := by
    have hsplit : q = oddCount T n i + q2 := by
      dsimp [q, q2, m]
      rw [← hik, s0345_oddCount_add]
    omega
  have hTkm : T^[k] m = T^[j] n := by
    dsimp [m]
    rw [← Function.iterate_add_apply, Nat.add_comm, hik]
  have hstep1 : 2 ^ q2 * n < 3 ^ q2 * j ^ 15 := by
    have h1 : 2 ^ q2 * n < 2 ^ q2 * (T^[k] m + 1) := by
      apply Nat.mul_lt_mul_of_pos_left
      · rw [hTkm]; omega
      · positivity
    have h2 : 2 ^ q2 * (T^[k] m + 1) ≤ 3 ^ q2 * (m + 1) := s0345_iter_bound m k
    have h3 : 3 ^ q2 * (m + 1) ≤ 3 ^ q2 * j ^ 15 :=
      Nat.mul_le_mul_left _ hdip
    exact lt_of_lt_of_le h1 (h2.trans h3)
  have hstep2 : 2 ^ q * n < 3 ^ q * j ^ 15 := by
    calc 2 ^ q * n
        = 2 ^ (q - q2) * (2 ^ q2 * n) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hq2_le]
      _ < 2 ^ (q - q2) * (3 ^ q2 * j ^ 15) :=
          Nat.mul_lt_mul_of_pos_left hstep1 (by positivity)
      _ ≤ 3 ^ (q - q2) * (3 ^ q2 * j ^ 15) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ = 3 ^ q * j ^ 15 := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hq2_le]
  have hpow : (2 ^ q * n) ^ 1585 < (3 ^ q * j ^ 15) ^ 1585 :=
    Nat.pow_lt_pow_left hstep2 (by decide)
  have h3_le : 3 ^ (1585 * q) ≤ 2 ^ (585 * j) * 2 ^ (1585 * q) := by
    have hA : 3 ^ (585 * q) ≤ 2 ^ (585 * j) := by
      calc 3 ^ (585 * q) = (3 ^ q) ^ 585 := by rw [mul_comm, pow_mul]
        _ ≤ (2 ^ j) ^ 585 := Nat.pow_le_pow_left (Nat.le_of_lt h3q) 585
        _ = 2 ^ (585 * j) := by rw [← pow_mul, mul_comm]
    have hB : 3 ^ (1000 * q) ≤ 2 ^ (1585 * q) := by
      calc 3 ^ (1000 * q) = (3 ^ 1000) ^ q := by rw [pow_mul]
        _ ≤ (2 ^ 1585) ^ q := Nat.pow_le_pow_left s0345_pow_3_1000 q
        _ = 2 ^ (1585 * q) := by rw [← pow_mul]
    calc 3 ^ (1585 * q) = 3 ^ (585 * q) * 3 ^ (1000 * q) := by
          rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ (585 * j) * 2 ^ (1585 * q) := Nat.mul_le_mul hA hB
  have hfinal : 2 ^ (1585 * q) * n ^ 1585 < 2 ^ (1585 * q) * (2 ^ (585 * j) * j ^ 23775) := by
    calc 2 ^ (1585 * q) * n ^ 1585
        = (2 ^ q * n) ^ 1585 := by rw [mul_pow, ← pow_mul, mul_comm q 1585]
      _ < (3 ^ q * j ^ 15) ^ 1585 := hpow
      _ = 3 ^ (1585 * q) * j ^ 23775 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm q 1585]
      _ ≤ 2 ^ (585 * j) * 2 ^ (1585 * q) * j ^ 23775 :=
          Nat.mul_le_mul_right _ h3_le
      _ = 2 ^ (1585 * q) * (2 ^ (585 * j) * j ^ 23775) := by ring
  exact Nat.lt_of_mul_lt_mul_left hfinal

end Collatz.P
