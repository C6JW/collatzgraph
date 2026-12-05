import Collatz.Known.Tasks.T010
import Collatz.Known.Sol.T003
import Collatz.Known.Sol.T004
import Collatz.Known.Sol.T009
import Collatz.Known.Sol1

namespace Collatz.Loop

/-- On a cycle of period `p` with `a` odd steps, `m` laps contain `m * a` odd steps. -/
theorem oddCount_cycle {x p : ℕ} (h : T^[p] x = x) : ∀ m,
    oddCount T x (p * m) = m * oddCount T x p := by
  intro m
  induction m with
  | zero => simp [oddCount]
  | succ m ih =>
    rw [Nat.mul_succ, oddCount_add, ih, Collatz.iter_period h]
    ring

theorem T010_proved : T010_statement := by
  intro n hn
  constructor
  · intro hU c d hcd
    exact T004_proved n c d hU hcd
  · intro H
    intro hB
    obtain ⟨i, j, hij, hrep⟩ := repeat_of_bounded hB
    set x := T^[i] n with hx
    set p := j - i with hpdef
    have hp : 0 < p := by omega
    have hxpos : 0 < x := Collatz.iter_pos hn i
    have hcyc : T^[p] x = x := by
      rw [hx, ← Function.iterate_add_apply, show p + i = j by omega, ← hrep]
    set a := oddCount T x p with ha
    have h3 : 3 ^ a < 2 ^ p := ((T003_proved.2 x p hxpos hp).mp hcyc).1
    obtain ⟨T0, hT0⟩ := geom_beats (3 ^ a) (2 ^ p) 3 h3
    set N := T0 + 1
    have hcd : 3 ^ (a * N + 1) < 2 ^ (p * N) := by
      have := hT0 N (by omega)
      rw [pow_succ, pow_mul, pow_mul]
      linarith
    obtain ⟨K, hK⟩ := H (a * N + 1) (p * N) hcd
    set O := oddCount T n i
    set m := K + N * O + 1
    have hk := hK (i + p * m) (by
      have : m ≤ p * m := Nat.le_mul_of_pos_left m hp
      omega)
    have hoc : oddCount T n (i + p * m) = O + m * a := by
      rw [oddCount_add, ← hx, oddCount_cycle hcyc]
    rw [hoc] at hk
    have h1 : p * (N * O) < p * m := Nat.mul_lt_mul_of_pos_left (by omega) hp
    have e1 : (a * N + 1) * (i + p * m) = a * N * i + i + a * N * p * m + p * m := by ring
    have e2 : p * N * (O + m * a) = p * (N * O) + a * N * p * m := by ring
    rw [e1, e2] at hk
    generalize a * N * p * m = Z at hk
    generalize p * (N * O) = Y at hk h1
    generalize p * m = W at hk h1
    omega

end Collatz.Loop
