import Collatz.S.S0301

open Collatz in
theorem Collatz.P.S0301 : Collatz.S.S0301 := by
  intro h2 h94 h197 n hn
  by_contra h
  have hall : ∀ k : ℕ, T^[k] n % 2 = 0 → T^[k] n % 8 = 6 := by
    intro k hk
    by_contra hne
    exact h ⟨k, hk, hne⟩
  obtain ⟨M, hM⟩ := (h94.mp h2) n hn
  obtain ⟨k, hk⟩ := h197 n hn hall M
  exact absurd (hM k) (not_le.mpr hk)
