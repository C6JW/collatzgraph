import Collatz.S.S0332

theorem Collatz.P.S0332 : Collatz.S.S0332 := by
  intro h24 m hm
  refine ⟨51, 0, ?_⟩
  intro x _
  have hempty : {n : ℕ | 2 ≤ n ∧ n ≤ x ∧ ∃ k : ℕ, 3 ^ (oddCount T n k) < 2 ^ k ∧
      (∀ j, j < k → 2 ^ j ≤ 3 ^ (oddCount T n j)) ∧ n ^ 51 ≤ 2 ^ k} = ∅ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hn2, _, k, hlt, hmin, h51⟩
    have h50 : 2 ^ k ≤ n ^ 50 := h24 n k hn2 hlt hmin
    have hstrict : n ^ 50 < n ^ 51 := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  rw [hempty, Set.ncard_empty, Nat.zero_pow (by omega)]
  exact Nat.zero_le x
