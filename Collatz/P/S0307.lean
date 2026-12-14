import Collatz.S.S0307
import Collatz.P.S0210
import Collatz.P.S0022

theorem Collatz.P.S0307 : Collatz.S.S0307 := by
  intro hd n k hn hcross hstay
  have hk : 100000 < k := by
    by_contra hle
    obtain ⟨j, hjk, hlt⟩ := Collatz.P.S0022 n k hn (by omega) hcross
    have := hstay j hjk
    omega
  have hn_big : 2 ^ 40 < n := by
    by_contra hle
    obtain ⟨j, hj, hlt⟩ := hd n hn (by omega)
    have := hstay j (by omega)
    omega
  exact ⟨hn_big, Collatz.P.S0210 n k (by omega) hcross hstay⟩
