import Collatz.S.S0302
import Mathlib.Data.Fintype.Pigeonhole

open Collatz in
private lemma T_pos_of_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T
  split_ifs <;> omega

open Collatz in
private lemma T_iter_pos_of_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact T_pos_of_pos ih

open Collatz in
theorem Collatz.P.S0302 : Collatz.S.S0302 := by
  intro h300 h2 h94 n hn
  obtain ⟨M, hM⟩ := (h94.mp h2) n hn
  have hlt : Fintype.card (Fin (M + 1)) < Fintype.card (Fin (M + 2)) := by simp
  obtain ⟨a, b, hab, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt
      (f := fun i : Fin (M + 2) => (⟨T^[i.1] n, Nat.lt_succ_of_le (hM i.1)⟩ : Fin (M + 1))) hlt
  have hval : T^[a.1] n = T^[b.1] n := congrArg Fin.val heq
  clear heq
  wlog hlt_ab : a.1 < b.1 generalizing a b
  · exact this b a hab.symm hval.symm (lt_of_le_of_ne (not_lt.mp hlt_ab) (fun h => hab (Fin.ext h.symm)))
  have hper : T^[b.1 - a.1] (T^[a.1] n) = T^[a.1] n := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt_ab), ← hval]
  obtain ⟨k, hk⟩ := h300 (T^[a.1] n) (b.1 - a.1) (T_iter_pos_of_pos hn a.1) (Nat.sub_pos_of_lt hlt_ab) hper
  refine ⟨k + a.1, ?_⟩
  rwa [Function.iterate_add_apply]
