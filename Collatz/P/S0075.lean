import Collatz.S.S0075

open Collatz in
theorem Collatz.P.S0075 : Collatz.S.S0075 := by
  intro hShort hLarge hGrowth hVerified n k hn hNoReach hk
  classical
  have hExists : ∃ j, 3 ^ oddCount T n j < 2 ^ j := ⟨k, hk⟩
  let first := Nat.find hExists
  have hCross : 3 ^ oddCount T n first < 2 ^ first := Nat.find_spec hExists
  have hLe : first ≤ k := Nat.find_min' hExists hk
  have hEarlier : ∀ j, j < first → 2 ^ j ≤ 3 ^ oddCount T n j := by
    intro j hj
    exact Nat.le_of_not_gt (Nat.find_min hExists hj)
  rcases hGrowth n first hn hCross hEarlier with hShortLen | hLargeSeed
  · by_contra hNoDrop
    have hRise : n ≤ T^[first] n :=
      Nat.le_of_not_gt fun h => hNoDrop ⟨first, hLe, h⟩
    have hHeavy := hShort hVerified n (by omega) hNoReach 0 first hShortLen
      (by simpa only [Function.iterate_zero_apply] using hRise)
    exact hCross.not_ge (by simpa only [Function.iterate_zero_apply] using hHeavy)
  · have hPos : 1 ≤ first := by
      by_contra! h
      have hz : first = 0 := by omega
      simp [hz, oddCount] at hCross
    obtain ⟨j, hj, h⟩ := hLarge n first hn hPos hLargeSeed hCross
    exact ⟨j, hj.trans hLe, h⟩

