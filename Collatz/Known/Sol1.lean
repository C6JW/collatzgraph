import Collatz.Known.Statements

/-! Unit 1: every point of a nontrivial cycle lies above the verified range. -/

namespace Collatz

theorem T_one : T 1 = 2 := by decide

theorem T_two : T 2 = 1 := by decide

theorem T_pos {n : ℕ} (h : 0 < n) : 0 < T n := by
  unfold T
  split_ifs <;> omega

theorem iter_pos {n : ℕ} (h : 0 < n) (i : ℕ) : 0 < T^[i] n := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact T_pos ih

theorem iter_one (j : ℕ) : T^[j] 1 = 1 ∨ T^[j] 1 = 2 := by
  induction j with
  | zero => left; rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h <;> rw [h]
    · right; exact T_one
    · left; exact T_two

theorem iter_period {x p : ℕ} (h : T^[p] x = x) (m : ℕ) : T^[p * m] x = x := by
  rw [Function.iterate_mul]
  exact Function.iterate_fixed h m

theorem LIB_08 : LIB_08_statement := by
  intro N x p hN hx hp hcyc h1 h2 i
  by_contra hle
  have hle' : T^[i] x ≤ N := Nat.le_of_not_lt hle
  obtain ⟨k, hk⟩ := hN _ (iter_pos hx i) hle'
  have hki : T^[k + i] x = 1 := by
    rw [Function.iterate_add_apply]; exact hk
  have hm : T^[p * (k + i)] x = x := iter_period hcyc (k + i)
  have hge : k + i ≤ p * (k + i) := Nat.le_mul_of_pos_left _ hp
  have hsplit : p * (k + i) = (p * (k + i) - (k + i)) + (k + i) := by omega
  rw [hsplit, Function.iterate_add_apply, hki] at hm
  rcases iter_one (p * (k + i) - (k + i)) with h | h
  · exact h1 (hm.symm.trans h)
  · exact h2 (hm.symm.trans h)

end Collatz
