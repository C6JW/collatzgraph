import Collatz.S.S0082

theorem Collatz.P.S0082 : Collatz.S.S0082 := by
  intro h69 n j hn h3 hle
  obtain ⟨i, hi, hodd, hsmall⟩ := h69 n j hn h3 hle
  exact ⟨i, hi, hodd, Or.inl hsmall⟩
