import Collatz.S.S0305

theorem Collatz.P.S0305 : Collatz.S.S0305 := by
  intro h304 m hm hmod
  obtain ⟨k, h1 | h5 | h4⟩ := h304 m hm
  · exact ⟨k, Or.inl h1⟩
  · exact ⟨k, Or.inr h5⟩
  · have h2 : Collatz.D.Um3^[k] m % 2 = 0 := by omega
    have h8 := hmod k h2
    omega
