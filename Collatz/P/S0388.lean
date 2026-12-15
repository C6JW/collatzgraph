import Collatz.S.S0388

namespace Collatz.P.S0388Aux

open Collatz

private lemma T_iter_periodic_tail {n i d : ℕ} (hd : 0 < d) (heq : T^[i] n = T^[i + d] n) :
    ∀ t : ℕ, T^[i + t] n = T^[i + t % d] n := by
  have hmul : ∀ q : ℕ, T^[i + d * q] n = T^[i] n := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have h1 : i + d * (q + 1) = d + (i + d * q) := by ring
      rw [h1, Function.iterate_add_apply, ih, ← Function.iterate_add_apply, add_comm, ← heq]
  intro t
  have h1 : i + t = (t % d) + (i + d * (t / d)) := by
    have := Nat.div_add_mod t d
    omega
  rw [h1, Function.iterate_add_apply, hmul (t / d), ← Function.iterate_add_apply, add_comm]

end Collatz.P.S0388Aux

open Collatz Collatz.P.S0388Aux

theorem Collatz.P.S0388 : Collatz.S.S0388 := by
  intro h376 n s hn hlt hge
  have hs_pos : 0 < s := by
    by_contra h0
    have : s = 0 := by omega
    subst this
    simp at hlt
  have hdist : ∀ i j : ℕ, i < j → j < s → T^[i] n ≠ T^[j] n := by
    intro i j hij hjs heq
    have hd : 0 < j - i := by omega
    have heq' : T^[i] n = T^[i + (j - i)] n := by
      rw [Nat.add_sub_cancel' (le_of_lt hij)]; exact heq
    have hs_eq : T^[s] n = T^[i + (s - i) % (j - i)] n := by
      have h1 : s = i + (s - i) := by omega
      conv_lhs => rw [h1]
      exact T_iter_periodic_tail hd heq' (s - i)
    have hidx_lt : i + (s - i) % (j - i) < s := by
      have hmod_lt : (s - i) % (j - i) < j - i := Nat.mod_lt _ hd
      omega
    have hge_s := hge (i + (s - i) % (j - i)) hidx_lt
    rw [← hs_eq] at hge_s
    omega
  have hpart1 : ∀ j, j < s → 2 ^ j < 2 * 3 ^ (oddCount T n j) := by
    intro j hjs
    have hlin := h376 n j (by omega)
      (fun a b hab hbj => hdist a b hab (lt_trans hbj hjs))
      (fun a haj => by have := hge a (lt_trans haj hjs); omega)
    have hge_j : n ≤ T^[j] n := hge j hjs
    have hmul : 2 ^ j * n < 2 * 3 ^ (oddCount T n j) * n := by
      calc
        2 ^ j * n ≤ 2 ^ j * T^[j] n := Nat.mul_le_mul_left _ hge_j
        _ < 2 * n * 3 ^ (oddCount T n j) := hlin
        _ = 2 * 3 ^ (oddCount T n j) * n := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  refine ⟨hpart1, ?_⟩
  have hprev := hpart1 (s - 1) (by omega)
  have hs_eq : s = (s - 1) + 1 := by omega
  have hodd_le : oddCount T n (s - 1) ≤ oddCount T n s := by
    conv_rhs => rw [hs_eq]
    simp [oddCount]
  have hpow_le : 3 ^ (oddCount T n (s - 1)) ≤ 3 ^ (oddCount T n s) :=
    Nat.pow_le_pow_right (by norm_num) hodd_le
  calc
    2 ^ s = 2 ^ ((s - 1) + 1) := by rw [← hs_eq]
    _ = 2 * 2 ^ (s - 1) := by rw [pow_succ, mul_comm]
    _ < 2 * (2 * 3 ^ (oddCount T n (s - 1))) := Nat.mul_lt_mul_of_pos_left hprev (by norm_num)
    _ = 4 * 3 ^ (oddCount T n (s - 1)) := by ring
    _ ≤ 4 * 3 ^ (oddCount T n s) := Nat.mul_le_mul_left 4 hpow_le
