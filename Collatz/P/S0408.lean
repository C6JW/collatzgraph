import Collatz.S.S0408
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Collatz

namespace Collatz.P.S0408Aux

private lemma affine_le (n : ℕ) : ∀ k : ℕ, n * 3 ^ (oddCount T n k) ≤ 2 ^ k * T^[k] n := by
  intro k
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [oddCount, pow_add, ← Nat.mul_assoc, Function.iterate_succ_apply', pow_succ]
    set y := T^[k] n
    by_cases he : y % 2 = 0
    · have hTy : T y = y / 2 := by unfold T; exact ite_eq_left he
      have h2y : 2 * T y = y := by omega
      rw [he, pow_zero, Nat.mul_one]
      calc
        n * 3 ^ oddCount T n k ≤ 2 ^ k * y := ih
        _ = 2 ^ k * (2 * T y) := by rw [h2y]
        _ = 2 ^ k * 2 * T y := by ring
    · have ho : y % 2 = 1 := by omega
      have hTy : T y = (3 * y + 1) / 2 := by unfold T; exact ite_eq_right (by omega)
      have h2y : 3 * y ≤ 2 * T y := by omega
      rw [ho, pow_one]
      calc
        n * 3 ^ oddCount T n k * 3 ≤ (2 ^ k * y) * 3 := Nat.mul_le_mul_right 3 ih
        _ = 2 ^ k * (3 * y) := by ring
        _ ≤ 2 ^ k * (2 * T y) := Nat.mul_le_mul_left _ h2y
        _ = 2 ^ k * 2 * T y := by ring

end Collatz.P.S0408Aux

theorem Collatz.P.S0408 : Collatz.S.S0408 := by
  classical
  intro h280 m hm hm3 N
  let firstHit : ℕ → ℕ := fun x =>
    if h : ∃ k : ℕ, T^[k] x = m then Nat.find h else 0
  let K := (Finset.range N).sum firstHit + 1
  obtain ⟨n, k, hKk, hkm, hfirst, hdens⟩ := h280 m hm hm3 K
  have hNn : N ≤ n := by
    by_contra hlt
    push Not at hlt
    have hex : ∃ j : ℕ, T^[j] n = m := ⟨k, hkm⟩
    have hfind : Nat.find hex = k := by
      apply le_antisymm
      · exact Nat.find_min' hex hkm
      · by_contra hlt'
        push Not at hlt'
        exact hfirst (Nat.find hex) hlt' (Nat.find_spec hex)
    have hfh : firstHit n = k := by
      simp [firstHit, hex, hfind]
    have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hlt
    have hle : firstHit n ≤ (Finset.range N).sum firstHit :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    unfold K at hKk
    omega
  refine ⟨n, k, hNn, hkm, hfirst, ?_⟩
  have haff : n * 3 ^ oddCount T n k ≤ 2 ^ k * m := by
    have := Collatz.P.S0408Aux.affine_le n k
    rwa [hkm] at this
  have hpow29 : n ^ 29 * 3 ^ (29 * oddCount T n k) ≤ m ^ 29 * 2 ^ (29 * k) := by
    have h1 := Nat.pow_le_pow_left haff 29
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (oddCount T n k) 29,
      Nat.mul_comm k 29, Nat.mul_comm (2 ^ (29 * k)) (m ^ 29)] at h1
    exact h1
  have h3le : 3 ^ (14 * k) ≤ 3 ^ (29 * oddCount T n k + 86) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 3) hdens
  calc
    n ^ 29 * 3 ^ (14 * k) ≤ n ^ 29 * 3 ^ (29 * oddCount T n k + 86) :=
      Nat.mul_le_mul_left _ h3le
    _ = 3 ^ 86 * (n ^ 29 * 3 ^ (29 * oddCount T n k)) := by rw [pow_add]; ring
    _ ≤ 3 ^ 86 * (m ^ 29 * 2 ^ (29 * k)) := Nat.mul_le_mul_left _ hpow29
    _ = 3 ^ 86 * m ^ 29 * 2 ^ (29 * k) := by ring
