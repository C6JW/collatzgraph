import Collatz.S.S0414

theorem Collatz.P.S0414 : Collatz.S.S0414 := by
  intro h406 m hm
  obtain ⟨C, hC⟩ := h406 m hm
  exact ⟨C, fun n k hk _ => hC n k hk⟩
