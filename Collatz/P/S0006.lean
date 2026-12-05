import Collatz.S.S0006
import Collatz.Known.Sol.T010

open Collatz Collatz.Loop

theorem Collatz.P.S0006 : Collatz.S.S0006 := by
  intro h3 h4 n hn
  -- the orbit is bounded
  have hB : BoundedOrbit n := by
    by_contra hU
    obtain ⟨K, hK⟩ := T004_proved n 5 8 hU (by norm_num)
    obtain ⟨k, hk, hk'⟩ := h3 n hn K
    have := hK k hk
    omega
  obtain ⟨i, j, hij, hrep⟩ := repeat_of_bounded hB
  set x := T^[i] n with hx
  set p := j - i with hpdef
  have hp : 0 < p := by omega
  have hxpos : 0 < x := Collatz.iter_pos hn i
  have hcyc : T^[p] x = x := by
    rw [hx, ← Function.iterate_add_apply, show p + i = j by omega, ← hrep]
  set a := oddCount T x p with ha
  have hdens : 8 * a ≤ 5 * p := by
    by_contra hc
    obtain ⟨k, hk, hk'⟩ := h3 x hxpos (p * (5 * p))
    set q := k / p
    set r := k % p
    have hkqr : k = p * q + r := (Nat.div_add_mod k p).symm
    have hr : r < p := Nat.mod_lt _ hp
    have hq : 5 * p ≤ q := by
      rw [Nat.le_div_iff_mul_le hp]; nlinarith
    have hoc : q * a ≤ oddCount T x k := by
      rw [hkqr, oddCount_add, oddCount_cycle hcyc, ← ha]; exact Nat.le_add_right _ _
    have h1 : 8 * (q * a) < 5 * (p * q + r) := by rw [← hkqr]; omega
    have h2 : 5 * (p * q + r) < 5 * p * q + 5 * p := by nlinarith
    have h3' : (5 * p + 1) * q ≤ 8 * a * q := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  rcases h4 x p hxpos hp hcyc hdens with h | h
  · exact ⟨i, h⟩
  · exact ⟨i + 1, by rw [Function.iterate_succ_apply', ← hx, h]; decide⟩
