import Collatz.S.S0093
import Collatz.P.S0088

theorem Collatz.P.S0093 : Collatz.S.S0093 := by
  intro m hm hinf
  by_contra hndiv
  have hbdd : ∃ B : ℕ, ∀ j, Collatz.T^[j] m ≤ B := by
    by_contra hnb
    exact hndiv (fun B => by
      by_contra hle
      exact hnb ⟨B, fun j => Nat.not_lt.mp (fun h => hle ⟨j, h⟩)⟩)
  obtain ⟨B, hB⟩ := hbdd
  have hdiv := (Collatz.P.S0088 m (by omega)).mpr ⟨B, fun t => by
    calc 2 ^ t * Collatz.T^[t] m ≤ 2 ^ t * B := Nat.mul_le_mul_left _ (hB t)
      _ = B * 2 ^ t := Nat.mul_comm _ _
      _ ≤ B * 3 ^ (Collatz.oddCount Collatz.T m t) := Nat.mul_le_mul_left _ (hinf t)⟩
  exact hndiv hdiv
