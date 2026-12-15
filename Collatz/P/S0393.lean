import Collatz.S.S0393

open Collatz

theorem Collatz.P.S0393 : Collatz.S.S0393 := by
  intro h023 m K _hm hbig hK
  classical
  have hex : ∃ k, 3 ^ (oddCount T m k) < 2 ^ k := ⟨K, hK⟩
  let k := Nat.find hex
  have hk_lt : 3 ^ (oddCount T m k) < 2 ^ k := Nat.find_spec hex
  have hk_min : ∀ j, j < k → 2 ^ j ≤ 3 ^ (oddCount T m j) := by
    intro j hj
    have hnot : ¬ (3 ^ (oddCount T m j) < 2 ^ j) := Nat.find_min hex hj
    omega
  have hle_m_pow : m ≤ (4 * m) ^ 20 := by
    have h1 : m ≤ 4 * m := by omega
    have h2 : 4 * m ≤ (4 * m) ^ 20 := Nat.le_self_pow (by norm_num) (4 * m)
    exact le_trans h1 h2
  rcases h023 m k (by omega) hk_lt hk_min with hsmall | hpow
  · exact ⟨k, le_trans (by omega : k ≤ m) hle_m_pow, hk_lt⟩
  · have hk_le_pow : k ≤ k ^ 15 := Nat.le_self_pow (by norm_num) k
    exact ⟨k, le_trans (le_trans hk_le_pow hpow) hle_m_pow, hk_lt⟩
