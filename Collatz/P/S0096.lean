import Collatz.S.S0096

theorem Collatz.P.S0096 : Collatz.S.S0096 := by
  intro h93 h48
  constructor
  · intro h02 n hn
    by_contra hnb
    have hdiv : ∀ B : ℕ, ∃ j, B < Collatz.T^[j] n := by
      intro B
      by_contra hle
      exact hnb ⟨B, fun j => Nat.not_lt.mp (fun h => hle ⟨j, h⟩)⟩
    obtain ⟨t, ht2, hinf⟩ := h48 n hn hdiv
    obtain ⟨k, hk⟩ := h02 (Collatz.T^[t] n) ht2
    exact Nat.not_lt.mpr (hinf k) hk
  · intro hnd n hn2
    by_contra hno
    have hinf : ∀ k, 2 ^ k ≤ 3 ^ (Collatz.oddCount Collatz.T n k) := fun k =>
      Nat.not_lt.mp (fun hk => hno ⟨k, hk⟩)
    obtain ⟨M, hM⟩ := hnd n (by omega)
    obtain ⟨j, hj⟩ := h93 n hn2 hinf M
    exact Nat.not_lt.mpr (hM j) hj
