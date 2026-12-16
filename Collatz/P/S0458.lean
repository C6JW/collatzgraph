import Collatz.S.S0458

namespace Collatz.P

open Collatz

private lemma T_pos {x : ℕ} (hx : 0 < x) : 0 < T x := by
  unfold T
  split_ifs <;> omega

private lemma T_iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact T_pos ih

private lemma T_iter_one_le_two (m : ℕ) : T^[m] 1 ≤ 2 := by
  have h : T^[m] 1 = 1 ∨ T^[m] 1 = 2 := by
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rcases ih with h | h
      · right
        rw [Function.iterate_succ_apply', h]
        rfl
      · left
        rw [Function.iterate_succ_apply', h]
        rfl
  omega

private lemma min_hit_distinct {n j k : ℕ}
    (hk : T^[k] n = T^[j] n)
    (hmin : ∀ m, m < k → T^[m] n ≠ T^[j] n) :
    ∀ a b : ℕ, a < b → b < k → T^[a] n ≠ T^[b] n := by
  intro a b hab hbk heq
  have hlt : a + (k - b) < k := by omega
  have hstep : T^[a + (k - b)] n = T^[j] n := by
    rw [add_comm, Function.iterate_add_apply, heq, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (le_of_lt hbk), hk]
  exact hmin _ hlt hstep

theorem S0458 : Collatz.S.S0458 := by
  intro h250 h376 n t hn ht j
  classical
  by_cases hhit : ∃ r : ℕ, r ≤ t ∧ T^[r] n = 1
  · let r0 := Nat.find hhit
    have hr0_spec : r0 ≤ t ∧ T^[r0] n = 1 := Nat.find_spec hhit
    have hr0_min : ∀ u, u < r0 → T^[u] n ≠ 1 := by
      intro u hu h1
      exact Nat.find_min hhit hu ⟨by omega, h1⟩
    by_cases hj : r0 ≤ j
    · refine ⟨0, Nat.zero_le t, ?_⟩
      have hval : T^[j] n = T^[j - r0] 1 := by
        rw [← hr0_spec.2, ← Function.iterate_add_apply, Nat.sub_add_cancel hj]
      rw [hval]
      have hle : T^[j - r0] 1 ≤ 2 := T_iter_one_le_two (j - r0)
      have : oddCount T n 0 = 0 := rfl
      rw [this]
      simp only [pow_zero, one_mul, mul_one]
      omega
    · have hex : ∃ m : ℕ, T^[m] n = T^[j] n := ⟨j, rfl⟩
      let k := Nat.find hex
      have hk_eq : T^[k] n = T^[j] n := Nat.find_spec hex
      have hk_le_j : k ≤ j := Nat.find_min' hex rfl
      have hk_min : ∀ m, m < k → T^[m] n ≠ T^[j] n := fun m hm => Nat.find_min hex hm
      have hdist := min_hit_distinct hk_eq hk_min
      have hgt1 : ∀ u : ℕ, u < k → 1 < T^[u] n := by
        intro u hu
        have hpos := T_iter_pos hn u
        have hne1 := hr0_min u (by omega)
        omega
      have hbound := h376 n k hn hdist hgt1
      rw [hk_eq] at hbound
      exact ⟨k, by omega, le_of_lt hbound⟩
  · push_neg at hhit
    have hrep : ∃ a b : ℕ, a < b ∧ b ≤ t ∧ T^[a] n = T^[b] n := by
      by_contra hno
      push_neg at hno
      have h1 : T^[t] n = 1 := h250 n t hn (fun a b hab hbt => hno a b hab hbt) ht
      exact hhit t le_rfl h1
    rcases hrep with ⟨a, b, hab, hbt, hEq⟩
    have hex : ∃ m : ℕ, T^[m] n = T^[j] n := ⟨j, rfl⟩
    let k := Nat.find hex
    have hk_eq : T^[k] n = T^[j] n := Nat.find_spec hex
    have hk_min : ∀ m, m < k → T^[m] n ≠ T^[j] n := fun m hm => Nat.find_min hex hm
    have hk_lt_b : k < b := by
      by_contra hge
      push_neg at hge
      have hlt : a + (k - b) < k := by omega
      have hstep : T^[a + (k - b)] n = T^[j] n := by
        rw [add_comm, Function.iterate_add_apply, hEq, ← Function.iterate_add_apply,
          Nat.sub_add_cancel hge, hk_eq]
      exact hk_min _ hlt hstep
    have hdist := min_hit_distinct hk_eq hk_min
    have hgt1 : ∀ u : ℕ, u < k → 1 < T^[u] n := by
      intro u hu
      have hpos := T_iter_pos hn u
      have hne1 := hhit u (by omega)
      omega
    have hbound := h376 n k hn hdist hgt1
    rw [hk_eq] at hbound
    exact ⟨k, by omega, le_of_lt hbound⟩

end Collatz.P
