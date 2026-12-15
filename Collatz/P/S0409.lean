import Collatz.S.S0409

namespace Collatz.P.S0409Aux

open Collatz

lemma oddCount_add (f : ℕ → ℕ) (n a : ℕ) :
    ∀ b : ℕ, oddCount f n (a + b) = oddCount f n a + oddCount f (f^[a] n) b
  | 0 => by simp [oddCount]
  | b + 1 => by
    rw [← Nat.add_assoc, oddCount, oddCount, oddCount_add f n a b,
        Nat.add_comm a b, Function.iterate_add_apply]
    omega

lemma iterate_mul_fixed (f : ℕ → ℕ) (x p : ℕ) (h : f^[p] x = x) :
    ∀ r : ℕ, f^[r * p] x = x
  | 0 => by simp
  | r + 1 => by
    rw [Nat.succ_mul, Function.iterate_add_apply, h, iterate_mul_fixed f x p h r]

lemma oddCount_mul_fixed (f : ℕ → ℕ) (x p : ℕ) (h : f^[p] x = x) :
    ∀ r : ℕ, oddCount f x (r * p) = r * oddCount f x p
  | 0 => by simp [oddCount]
  | r + 1 => by
    rw [Nat.succ_mul, oddCount_add, oddCount_mul_fixed f x p h r, iterate_mul_fixed f x p h r]
    ring

end Collatz.P.S0409Aux

open Collatz Collatz.P.S0409Aux

theorem Collatz.P.S0409 : Collatz.S.S0409 := by
  intro h406 h004 x p hx hp hper
  obtain ⟨C, hC⟩ := h406 x hx
  have hle : 8 * oddCount T x p ≤ 5 * p := by
    have h1 := hC x ((C + 1) * p) (iterate_mul_fixed T x p hper (C + 1))
    rw [oddCount_mul_fixed T x p hper (C + 1)] at h1
    by_contra hgt
    have hge : 5 * p + 1 ≤ 8 * oddCount T x p := by omega
    nlinarith
  exact h004 x p hx hp hper hle
