import Collatz.S.S0308

theorem Collatz.P.S0308 : Collatz.S.S0308 := by
  intro h210 h022 hd n k hn hcross hstay
  have hk : 100000 < k := by
    by_contra hle
    obtain ⟨j, hjk, hlt⟩ := h022 n k hn (by omega) hcross
    have := hstay j hjk
    omega
  have hn_big : 2 ^ 40 < n := by
    by_contra hle
    obtain ⟨j, hj, hlt⟩ := hd n hn (by omega)
    have := hstay j (by omega)
    omega
  exact ⟨hn_big, h210 n k (by omega) hcross hstay⟩
