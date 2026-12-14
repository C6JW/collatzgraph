import Collatz.S.S0322

namespace Collatz.P.S0322Aux

private def sw (n k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card

private lemma sw_zero (n : ℕ) : sw n 0 = 0 := by
  simp only [sw, Finset.range_zero, Finset.filter_empty, Finset.card_empty]

private lemma sw_succ (n k : ℕ) :
    sw n (k + 1) = sw n k + if T^[k] n % 2 = 0 ∧ T^[k + 1] n % 2 = 1 then 1 else 0 := by
  unfold sw
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp only [Finset.mem_filter, Finset.mem_range, lt_irrefl, false_and, not_false_eq_true]
  · rfl

private lemma two_mul_T_even {n : ℕ} (h : n % 2 = 0) : 2 * T n = n := by
  simp [T, h]; omega

private lemma two_mul_T_odd_succ {n : ℕ} (h : n % 2 = 1) : 2 * (T n + 1) = 3 * (n + 1) := by
  simp [T, h]; omega

private lemma inv_step {n j y : ℕ} (hj : 0 < j)
    (hmin : ∀ i, i < j → T^[i] n % 2 = 1 → y ≤ T^[i] n) :
    ∀ k, k ≤ j →
      2 ^ k * (if k < j ∧ T^[k] n % 2 = 1 then T^[k] n + 1 else T^[k] n) *
          y ^ (sw n k + if T^[0] n % 2 = 1 then 1 else 0) ≤
        3 ^ (oddCount T n k) * n *
          (y + 1) ^ (sw n k + if T^[0] n % 2 = 1 then 1 else 0) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [pow_zero, one_mul, sw_zero, zero_add, oddCount, Function.iterate_zero_apply]
    by_cases h0 : n % 2 = 1
    · have hy : y ≤ n := hmin 0 hj (by simpa using h0)
      simp only [hj, h0, and_self, ↓reduceIte, pow_one]
      rw [Nat.add_mul, Nat.mul_add]
      omega
    · simp only [h0, and_false, ↓reduceIte, pow_zero, mul_one, le_refl]
  | succ k ih =>
    intro hk1
    have hkj : k < j := by omega
    have hk := ih (by omega)
    set e := sw n k + if T^[0] n % 2 = 1 then 1 else 0
    set A1 := if k + 1 < j ∧ T^[k + 1] n % 2 = 1 then T^[k + 1] n + 1 else T^[k + 1] n with hA1_def
    have hiter : T^[k + 1] n = T (T^[k] n) := Function.iterate_succ_apply' T k n
    by_cases hodd : T^[k] n % 2 = 1
    · have hsw : sw n (k + 1) = sw n k := by
        rw [sw_succ]
        have hne : ¬(T^[k] n % 2 = 0 ∧ T^[k + 1] n % 2 = 1) := by omega
        simp only [hne, ↓reduceIte, Nat.add_zero]
      have hAk : (if k < j ∧ T^[k] n % 2 = 1 then T^[k] n + 1 else T^[k] n) = T^[k] n + 1 := by
        simp only [hkj, hodd, and_self, ↓reduceIte]
      rw [hAk] at hk
      have hA1 : A1 ≤ T^[k + 1] n + 1 := by rw [hA1_def]; split_ifs <;> omega
      have h23 : 2 * A1 ≤ 3 * (T^[k] n + 1) := by
        calc 2 * A1 ≤ 2 * (T^[k + 1] n + 1) := Nat.mul_le_mul_left 2 hA1
          _ = 3 * (T^[k] n + 1) := by rw [hiter]; exact two_mul_T_odd_succ hodd
      rw [hsw, oddCount, hodd, pow_succ, pow_succ]
      calc 2 ^ k * 2 * A1 * y ^ e
          = 2 ^ k * (2 * A1) * y ^ e := by ring
        _ ≤ 2 ^ k * (3 * (T^[k] n + 1)) * y ^ e := by gcongr
        _ = 3 * (2 ^ k * (T^[k] n + 1) * y ^ e) := by ring
        _ ≤ 3 * (3 ^ oddCount T n k * n * (y + 1) ^ e) := Nat.mul_le_mul_left 3 hk
        _ = 3 ^ oddCount T n k * 3 * n * (y + 1) ^ e := by ring
    · have hev : T^[k] n % 2 = 0 := by omega
      have hAk : (if k < j ∧ T^[k] n % 2 = 1 then T^[k] n + 1 else T^[k] n) = T^[k] n := by
        simp only [hodd, and_false, ↓reduceIte]
      rw [hAk] at hk
      have hhalf : 2 * T^[k + 1] n = T^[k] n := by rw [hiter]; exact two_mul_T_even hev
      have hoddC : oddCount T n (k + 1) = oddCount T n k := by rw [oddCount, hev, Nat.add_zero]
      by_cases hnext : T^[k + 1] n % 2 = 1
      · have hsw : sw n (k + 1) = sw n k + 1 := by
          rw [sw_succ]
          simp only [hev, hnext, and_self, ↓reduceIte]
        have he1 : sw n (k + 1) + (if T^[0] n % 2 = 1 then 1 else 0) = e + 1 := by
          rw [hsw]; omega
        have hstep : 2 * A1 * y ≤ T^[k] n * (y + 1) := by
          rw [hA1_def]
          by_cases hlt : k + 1 < j
          · simp only [hlt, hnext, and_self, ↓reduceIte]
            have hy : y ≤ T^[k + 1] n := hmin (k + 1) hlt hnext
            have h1 : (T^[k + 1] n + 1) * y ≤ T^[k + 1] n * (y + 1) := by
              rw [Nat.add_mul, Nat.mul_add]; omega
            calc 2 * (T^[k + 1] n + 1) * y
                = 2 * ((T^[k + 1] n + 1) * y) := by ring
              _ ≤ 2 * (T^[k + 1] n * (y + 1)) := Nat.mul_le_mul_left 2 h1
              _ = 2 * T^[k + 1] n * (y + 1) := by ring
              _ = T^[k] n * (y + 1) := by rw [hhalf]
          · simp only [hlt, false_and, ↓reduceIte]
            calc 2 * T^[k + 1] n * y = T^[k] n * y := by rw [hhalf]
              _ ≤ T^[k] n * (y + 1) := Nat.mul_le_mul_left _ (Nat.le_succ y)
        rw [he1, hoddC, pow_succ 2 k, pow_succ y e, pow_succ (y + 1) e]
        calc 2 ^ k * 2 * A1 * (y ^ e * y)
            = 2 ^ k * (2 * A1 * y) * y ^ e := by ring
          _ ≤ 2 ^ k * (T^[k] n * (y + 1)) * y ^ e := by gcongr
          _ = (2 ^ k * T^[k] n * y ^ e) * (y + 1) := by ring
          _ ≤ (3 ^ oddCount T n k * n * (y + 1) ^ e) * (y + 1) := Nat.mul_le_mul_right (y + 1) hk
          _ = 3 ^ oddCount T n k * n * ((y + 1) ^ e * (y + 1)) := by ring
      · have hsw : sw n (k + 1) = sw n k := by
          rw [sw_succ]
          simp only [hnext, and_false, ↓reduceIte, Nat.add_zero]
        have hA1 : A1 = T^[k + 1] n := by
          rw [hA1_def]; simp only [hnext, and_false, ↓reduceIte]
        rw [hsw, hA1, hoddC, pow_succ 2 k]
        calc 2 ^ k * 2 * T^[k + 1] n * y ^ e
            = 2 ^ k * (2 * T^[k + 1] n) * y ^ e := by ring
          _ = 2 ^ k * T^[k] n * y ^ e := by rw [hhalf]
          _ ≤ 3 ^ oddCount T n k * n * (y + 1) ^ e := hk

theorem main : Collatz.S.S0322 := by
  intro n j y _ _ hmin
  change 2 ^ j * T^[j] n * y ^ (sw n j + 1) ≤ 3 ^ oddCount T n j * n * (y + 1) ^ (sw n j + 1)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [pow_zero, one_mul, Function.iterate_zero_apply, sw_zero, zero_add, pow_one, oddCount]
    exact Nat.mul_le_mul_left n (Nat.le_succ y)
  · have hinv := inv_step hj hmin j le_rfl
    simp only [lt_irrefl, false_and, ↓reduceIte] at hinv
    set e := sw n j + if T^[0] n % 2 = 1 then 1 else 0
    have he_le : e ≤ sw n j + 1 := by
      by_cases h0 : n % 2 = 1 <;> simp [e, h0]
    have hpow : y ^ (sw n j + 1 - e) ≤ (y + 1) ^ (sw n j + 1 - e) :=
      Nat.pow_le_pow_left (Nat.le_succ y) _
    calc 2 ^ j * T^[j] n * y ^ (sw n j + 1)
        = (2 ^ j * T^[j] n * y ^ e) * y ^ (sw n j + 1 - e) := by
          rw [mul_assoc (2 ^ j * T^[j] n), ← pow_add, Nat.add_sub_of_le he_le]
      _ ≤ (3 ^ oddCount T n j * n * (y + 1) ^ e) * (y + 1) ^ (sw n j + 1 - e) :=
          Nat.mul_le_mul hinv hpow
      _ = 3 ^ oddCount T n j * n * (y + 1) ^ (sw n j + 1) := by
          rw [mul_assoc (3 ^ oddCount T n j * n), ← pow_add, Nat.add_sub_of_le he_le]

end Collatz.P.S0322Aux

theorem Collatz.P.S0322 : Collatz.S.S0322 := Collatz.P.S0322Aux.main
