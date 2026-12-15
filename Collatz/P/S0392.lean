import Collatz.S.S0392

open Collatz

theorem Collatz.P.S0392 : Collatz.S.S0392 := by
  intro h263 h267 m K hm hbig hK
  rcases h267 m (by omega) with hA | hB
  · exact hA
  · obtain ⟨k, e, _hk1, hke, hlt, htight⟩ := hB
    by_cases hall : ∀ i, i ≤ k → 2 ^ i ≤ 3 ^ (oddCount T m i)
    · exact False.elim (h263 m k e hm hbig ⟨K, hK⟩ hall hke hlt htight)
    · push Not at hall
      obtain ⟨i, hik, hilt⟩ := hall
      exact ⟨i, by omega, hilt⟩
