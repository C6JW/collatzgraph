import Collatz.S.S0402
import Collatz.P.S0287

open Collatz Collatz.Loop Collatz.P.S0287Aux in
theorem Collatz.P.S0402 : Collatz.S.S0402 := by
  intro h400 ⟨q, hq, hwin⟩ n0 hn0
  obtain ⟨m, hm3, hreach_m⟩ := unit_ahead n0 hn0
  have hm_pos : 0 < m := by omega
  have hm_nd3 : ¬ 3 ∣ m := fun ⟨t, ht⟩ => by omega
  obtain ⟨X, hX⟩ := h400 m hm_pos hm_nd3 q hq
  obtain ⟨x, hxX, hx_win⟩ := hwin X
  obtain ⟨n, hxn, hqn, t, ht⟩ := hX x hxX
  have hn1 : Reaches T n 1 := hx_win n hxn hqn
  have hm1 : Reaches T m 1 := ht ▸ forward hn1 t
  exact reaches_trans hreach_m hm1
