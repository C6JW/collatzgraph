import Collatz.S.S0058
import Collatz.P.S0052
import Collatz.Known.Sol.T004
import Collatz.Known.Sol1

open Collatz

theorem Collatz.P.S0058 : Collatz.S.S0058 := by
  intro n hn unbounded
  have hU : ¬ Loop.BoundedOrbit n := by
    rintro ⟨B, hB⟩
    obtain ⟨i, hi⟩ := unbounded B
    exact (hB i).not_gt hi
  obtain ⟨start, tail⟩ := Loop.eventually_ge n hU 1500000001
  refine ⟨start, ?_⟩
  intro i j hi hj rising
  by_contra! gap
  -- S0052 would put a small odd value back on a tail entirely above the cutoff.
  obtain ⟨t, _, _, small⟩ :=
    Collatz.P.S0052 (T^[i] n) j (iter_pos hn i) hj gap rising
  have large := tail (t + i) (hi.trans (Nat.le_add_left i t))
  rw [Function.iterate_add_apply] at large
  omega
