import Collatz.S.S0349

namespace Collatz.P

theorem S0349 : Collatz.S.S0349 := by
  intro h346 h93 Y hY n hn hnY
  have hbdd : ∃ B : ℕ, ∀ j, T^[j] n ≤ B := by
    by_contra hnb
    have hunb : ∀ B : ℕ, ∃ j, B < T^[j] n := by
      intro B
      by_contra hle
      exact hnb ⟨B, fun j => Nat.le_of_not_lt fun h => hle ⟨j, h⟩⟩
    obtain ⟨i, hi_gt, hi_lt, hinf⟩ := h346 n hn hunb Y hnY
    obtain ⟨k, hk⟩ := hY (T^[i] n) hi_gt hi_lt
    exact Nat.not_lt_of_ge (hinf k) hk
  refine ⟨hbdd, fun hn2 => ?_⟩
  by_contra hno
  have hinf : ∀ k : ℕ, 2 ^ k ≤ 3 ^ (oddCount T n k) := fun k =>
    Nat.le_of_not_lt fun h => hno ⟨k, h⟩
  obtain ⟨B, hB⟩ := hbdd
  obtain ⟨j, hj⟩ := h93 n hn2 hinf B
  exact Nat.not_lt_of_ge (hB j) hj

end Collatz.P
