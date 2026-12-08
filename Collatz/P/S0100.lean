import Collatz.S.S0100

namespace Collatz.P

theorem S0100 : Collatz.S.S0100 := by
  intro h97 ⟨r, hr, hclean⟩ n hn
  by_contra h
  push_neg at h
  obtain ⟨X0, hX0⟩ := h97 n hn h r hr
  obtain ⟨X, hX, hm⟩ := hclean X0
  obtain ⟨s, hs1, hs2, hinf⟩ := hX0 X hX
  obtain ⟨k, hk⟩ := hm (T^[s] n) hs1 hs2
  exact Nat.not_lt_of_ge (hinf k) hk

end Collatz.P
