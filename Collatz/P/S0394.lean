import Collatz.S.S0394

theorem Collatz.P.S0394 : Collatz.S.S0394 := by
  intro h002 h391 m hm hbig
  obtain ⟨K, hK⟩ := h002 m (by omega)
  exact h391 m K hm hbig hK
