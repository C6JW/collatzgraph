import Collatz.S.S0094
import Collatz.P.S0048
import Collatz.P.S0088

theorem Collatz.P.S0094 : Collatz.S.S0094 := by
  constructor
  · intro h02 n hn
    by_contra hnb
    have hdiv : ∀ B : ℕ, ∃ j, B < Collatz.T^[j] n := by
      intro B
      by_contra hle
      exact hnb ⟨B, fun j => Nat.not_lt.mp (fun h => hle ⟨j, h⟩)⟩
    obtain ⟨t, ht2, hinf⟩ := Collatz.P.S0048 n hn hdiv
    obtain ⟨k, hk⟩ := h02 (Collatz.T^[t] n) ht2
    exact Nat.not_lt.mpr (hinf k) hk
  · intro hnd n hn2
    by_contra hno
    have hinf : ∀ k, 2 ^ k ≤ 3 ^ (Collatz.oddCount Collatz.T n k) := fun k =>
      Nat.not_lt.mp (fun hk => hno ⟨k, hk⟩)
    obtain ⟨M, hM⟩ := hnd n (by omega)
    have hdiv := (Collatz.P.S0088 n (by omega)).mpr ⟨M, fun t => by
      calc 2 ^ t * Collatz.T^[t] n ≤ 2 ^ t * M := Nat.mul_le_mul_left _ (hM t)
        _ = M * 2 ^ t := Nat.mul_comm _ _
        _ ≤ M * 3 ^ (Collatz.oddCount Collatz.T n t) := Nat.mul_le_mul_left _ (hinf t)⟩
    obtain ⟨j, hj⟩ := hdiv M
    exact Nat.not_lt.mpr (hM j) hj
