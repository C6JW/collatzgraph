import Collatz.S.S0005
import Collatz.Known.Sol.T001

theorem Collatz.P.S0005 : Collatz.S.S0005 := by
  intro h1 h2
  apply Collatz.Loop.reaches_one_of_lt
  intro n hn
  obtain ⟨k, hk⟩ := h2 n hn
  obtain ⟨j, _, hj⟩ := h1 n k hn hk
  exact ⟨j, hj⟩
