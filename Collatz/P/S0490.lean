import Collatz.S.S0490

open Collatz in
theorem Collatz.P.S0490 : Collatz.S.S0490 := by
  intro hnot n hn
  by_contra h
  push Not at h
  apply hnot
  intro C
  refine ⟨n, C * n, hn, ?_, fun j _ => h j⟩
  exact (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 4) (C * n))
