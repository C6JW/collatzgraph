import Collatz.S.S0329

theorem Collatz.P.S0329 : Collatz.S.S0329 := by
  intro h0327 h0008 h0007
  refine ⟨60, fun n k hn h32 hmin => ?_⟩
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hT1 : Collatz.D.T3d 1 = T := by
    funext x
    simp [Collatz.D.T3d, T]
  have hnk : n < k ^ 15 := by
    by_contra h
    have hle : k ^ 15 ≤ n := Nat.le_of_not_lt h
    obtain ⟨j, hj, hlt⟩ := h0008 n k hn hk hle h32
    exact absurd (hmin j hj) (not_le_of_gt hlt)
  have h07 := h0007 n k (by omega) hmin
  have h4n : (3 * n + 1) ^ oddCount T n k ≤ 2 ^ (2 * oddCount T n k) * n ^ oddCount T n k := by
    calc (3 * n + 1) ^ oddCount T n k
        ≤ (2 ^ 2 * n) ^ oddCount T n k := Nat.pow_le_pow_left (by omega) _
      _ = (2 ^ 2) ^ oddCount T n k * n ^ oddCount T n k := Nat.mul_pow _ _ _
      _ = 2 ^ (2 * oddCount T n k) * n ^ oddCount T n k := by rw [← Nat.pow_mul]
  have h2k : 2 ^ k ≤ 2 ^ (2 * oddCount T n k) :=
    Nat.le_of_mul_le_mul_right (h07.trans h4n) (Nat.pow_pos (by omega))
  have hk2a : k ≤ 2 * oddCount T n k :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2k
  have h27 := h0327 1 n k (by decide) (by decide)
  rw [hT1] at h27
  set m := ((Finset.range k).filter (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card
  have hklog : k ≤ 2 ^ (Nat.log 2 k + 1) :=
    Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k)
  have hn1 : n + 1 ≤ 2 ^ ((Nat.log 2 k + 1) * 15) := by
    calc n + 1 ≤ k ^ 15 := hnk
      _ ≤ (2 ^ (Nat.log 2 k + 1)) ^ 15 := Nat.pow_le_pow_left hklog 15
      _ = 2 ^ ((Nat.log 2 k + 1) * 15) := (Nat.pow_mul 2 _ 15).symm
  have h2a : 2 ^ oddCount T n k ≤ 2 ^ ((Nat.log 2 k + 1) * 15 * (2 * (m + 1))) := by
    calc 2 ^ oddCount T n k
        ≤ (n + 1) ^ (2 * (m + 1)) := h27
      _ ≤ (2 ^ ((Nat.log 2 k + 1) * 15)) ^ (2 * (m + 1)) := Nat.pow_le_pow_left hn1 _
      _ = 2 ^ ((Nat.log 2 k + 1) * 15 * (2 * (m + 1))) := (Nat.pow_mul 2 _ _).symm
  have ha : oddCount T n k ≤ (Nat.log 2 k + 1) * 15 * (2 * (m + 1)) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2a
  calc k ≤ 2 * oddCount T n k := hk2a
    _ ≤ 2 * ((Nat.log 2 k + 1) * 15 * (2 * (m + 1))) := Nat.mul_le_mul_left 2 ha
    _ = 60 * (m + 1) * (Nat.log 2 k + 1) := by ring
