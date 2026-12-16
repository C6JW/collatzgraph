import Collatz.S.S0457
import Collatz.P.S0249
import Collatz.P.S0250

/-!
# Orbit-height certificate at first passage (S0457)

For `n > 0`, if `n * 3 ^ (oddCount T n t) ≤ 2 ^ t`, then every iterate `T^[j] n` satisfies
`2 ^ i * T^[j] n ≤ 2 * n * 3 ^ (oddCount T n i)` for some `i ≤ t`.
If `T^[j] n ≤ 2`, then `i = 0` works directly. Otherwise `T^[j] n` must appear by step `t`
(either because the prefix `0..t` repeats, making the orbit eventually periodic within `0..t`,
or because `0..t` is repetition-free and `S0250` forces `T^[t] n = 1`, so all iterates after `t`
lie in `{1, 2}`). Taking the minimal `i` with `T^[i] n = T^[j] n` gives a repetition-free
segment above `1`, to which `S0249Aux.sharp` applies.
-/

namespace Collatz.P.S0457Aux
open Collatz Collatz.Loop Collatz.P.S0224Aux

lemma iter_pos_aux {n : ℕ} (hn : 0 < n) : ∀ k : ℕ, 0 < T^[k] n
  | 0 => hn
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := iter_pos_aux hn k
    rw [T]; split <;> omega

lemma iter_one (k : ℕ) : T^[k] 1 = 1 ∨ T^[k] 1 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · rw [h]; right; decide
    · rw [h]; left; decide

private lemma iter_periodic_shift {n a b : ℕ} (hab : a < b) (heq : T^[a] n = T^[b] n) :
    ∀ k : ℕ, T^[a + k * (b - a)] n = T^[a] n
  | 0 => by simp
  | k + 1 => by
    have ih := iter_periodic_shift hab heq k
    have hstep : a + (k + 1) * (b - a) = (b - a) + (a + k * (b - a)) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hstep, Function.iterate_add_apply, ih, ← Function.iterate_add_apply,
      show b - a + a = b by omega, ← heq]

lemma orbit_bounded_by_repeat {n a b : ℕ} (hab : a < b) (heq : T^[a] n = T^[b] n)
    (j : ℕ) : ∃ r : ℕ, r < b ∧ T^[r] n = T^[j] n := by
  by_cases hj : j < b
  · exact ⟨j, hj, rfl⟩
  · let p := b - a
    have hp : 0 < p := by omega
    let r := a + (j - a) % p
    have hr : r < b := by
      have hmod : (j - a) % p < p := Nat.mod_lt _ hp
      omega
    refine ⟨r, hr, ?_⟩
    have hdiv : j = (j - a) % p + (a + ((j - a) / p) * p) := by
      have := Nat.div_add_mod (j - a) p
      have : p * ((j - a) / p) = ((j - a) / p) * p := Nat.mul_comm _ _
      omega
    conv_rhs => rw [hdiv, Function.iterate_add_apply, iter_periodic_shift hab heq ((j - a) / p)]
    rw [← Function.iterate_add_apply, add_comm]

end Collatz.P.S0457Aux

theorem Collatz.P.S0457 : Collatz.S.S0457 := by
  classical
  intro n t hn hcross j
  by_cases hle : T^[j] n ≤ 2
  · refine ⟨0, Nat.zero_le t, ?_⟩
    simp only [pow_zero, one_mul, oddCount, mul_one]
    omega
  · have hgt : 2 < T^[j] n := by omega
    have hex : ∃ r : ℕ, r ≤ t ∧ T^[r] n = T^[j] n := by
      by_cases hrep : ∃ a b : ℕ, a < b ∧ b ≤ t ∧ T^[a] n = T^[b] n
      · obtain ⟨a, b, hab, hbt, heq⟩ := hrep
        obtain ⟨r, hrb, hr⟩ := Collatz.P.S0457Aux.orbit_bounded_by_repeat hab heq j
        exact ⟨r, by omega, hr⟩
      · have hdist : ∀ a b : ℕ, a < b → b ≤ t → T^[a] n ≠ T^[b] n := by
          intro a b hab hbt heq
          exact hrep ⟨a, b, hab, hbt, heq⟩
        have ht1 : T^[t] n = 1 := Collatz.P.S0250 n t hn hdist hcross
        by_cases hjt : j ≤ t
        · exact ⟨j, hjt, rfl⟩
        · have hstep : T^[j] n = T^[j - t] 1 := by
            rw [← ht1, ← Function.iterate_add_apply, show j - t + t = j by omega]
          rcases Collatz.P.S0457Aux.iter_one (j - t) with h1 | h2 <;> omega
    have hex_m : ∃ m : ℕ, T^[m] n = T^[j] n := by
      obtain ⟨r, _, hr⟩ := hex
      exact ⟨r, hr⟩
    let i := Nat.find hex_m
    have hi_eq : T^[i] n = T^[j] n := Nat.find_spec hex_m
    have hi_le : i ≤ t := by
      obtain ⟨r, hrt, hr⟩ := hex
      exact le_trans (Nat.find_min' hex_m hr) hrt
    have hsimple : Collatz.P.S0224Aux.Simple n i := by
      intro u v huv hvi heq
      have hlt : i - v + u < i := by omega
      apply Nat.find_min hex_m hlt
      rw [Function.iterate_add_apply, heq, ← Function.iterate_add_apply,
        show i - v + v = i by omega, hi_eq]
    have habove : Collatz.P.S0224Aux.Above n i := by
      intro m hm
      have hpos : 0 < T^[m] n := Collatz.P.S0457Aux.iter_pos_aux hn m
      by_contra hnot
      have hm1 : T^[m] n = 1 := by omega
      have hstep : T^[j] n = T^[i - m] 1 := by
        rw [← hi_eq, ← hm1, ← Function.iterate_add_apply, show i - m + m = i by omega]
      rcases Collatz.P.S0457Aux.iter_one (i - m) with h1 | h2 <;> omega
    have hsharp := Collatz.P.S0249Aux.sharp hn hsimple habove
    rw [hi_eq] at hsharp
    exact ⟨i, hi_le, le_of_lt hsharp⟩
