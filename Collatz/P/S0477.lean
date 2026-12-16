import Collatz.S.S0477

namespace Collatz.P.S0477Aux

open Collatz

lemma odd_run (r c : ℕ) (hc : 0 < c) :
    ∀ i : ℕ, i ≤ r → T^[i] (2 ^ r * c - 1) = 2 ^ (r - i) * 3 ^ i * c - 1 := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hi_lt : i < r := by omega
    have hprev := ih (le_of_lt hi_lt)
    rw [Function.iterate_succ_apply', hprev]
    have hri : r - i = (r - (i + 1)) + 1 := by omega
    set k : ℕ := 2 ^ (r - (i + 1)) * 3 ^ i * c
    have hk_pos : 0 < k := by positivity
    have heq : 2 ^ (r - i) * 3 ^ i * c = 2 * k := by
      dsimp only [k]
      rw [hri, pow_succ]
      ring
    have hodd : (2 * k - 1) % 2 ≠ 0 := by omega
    rw [heq, T, ite_eq_right hodd]
    have hrhs : 2 ^ (r - (i + 1)) * 3 ^ (i + 1) * c = 3 * k := by
      dsimp only [k]
      rw [pow_succ]
      ring
    rw [hrhs]
    omega

lemma even_run (e y : ℕ) :
    ∀ j : ℕ, j ≤ e → T^[j] (2 ^ e * y) = 2 ^ (e - j) * y := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_lt : j < e := by omega
    have hprev := ih (le_of_lt hj_lt)
    rw [Function.iterate_succ_apply', hprev]
    have hej : e - j = (e - (j + 1)) + 1 := by omega
    have heq : 2 ^ (e - j) * y = 2 * (2 ^ (e - (j + 1)) * y) := by
      rw [hej, pow_succ]
      ring
    have heven : (2 * (2 ^ (e - (j + 1)) * y)) % 2 = 0 := by omega
    rw [heq, T, ite_eq_left heven]
    omega

lemma log_two_pow_mul (r c : ℕ) (hc : 0 < c) :
    Nat.log 2 (2 ^ r * c) = r + Nat.log 2 c := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hne : 2 ^ r * c ≠ 0 := by positivity
    rw [pow_succ, mul_right_comm, Nat.log_mul_base (by decide) hne, ih]
    omega

end Collatz.P.S0477Aux

open Collatz Collatz.P.S0477Aux in
theorem Collatz.P.S0477 : Collatz.S.S0477 := by
  rintro ⟨C, h472⟩
  refine ⟨2 * C, ?_⟩
  intro r c e y hy heq
  have hc_pos : 0 < c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0, mul_zero] at heq
    omega
  set x : ℕ := 2 ^ r * c - 1
  have hx_pos : 0 < x := by
    by_contra hx0
    have h2rc : 2 ^ r * c = 1 := by
      have : 1 ≤ 2 ^ r * c := Nat.mul_pos (Nat.pow_pos (by decide)) hc_pos
      omega
    have hr0 : r = 0 := by
      by_contra hne
      have : 2 ≤ 2 ^ r := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ r by omega)
        simpa using this
      have : 2 ≤ 2 ^ r * c := by nlinarith
      omega
    subst hr0
    simp at h2rc
    subst h2rc
    have hpow : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
    have : 2 ^ e * y ≥ 1 := Nat.mul_pos (by omega) hy
    omega
  have hTr : T^[r] x = 2 ^ e * y := by
    have h1 := odd_run r c hc_pos r le_rfl
    simp only [Nat.sub_self, pow_zero, one_mul] at h1
    dsimp only [x]
    rw [h1, heq]
    omega
  have hsw_le1 :
      ((Finset.range (r + e)).filter
        (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card ≤ 1 := by
    have hsub :
        (Finset.range (r + e)).filter
          (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1) ⊆ {r + e - 1} := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at hi ⊢
      rcases hi with ⟨hi_lt, hi_even, hi1_odd⟩
      by_cases hir : i < r
      · have hval := odd_run r c hc_pos i (le_of_lt hir)
        have hri : r - i = (r - i - 1) + 1 := by omega
        have heven_prod : 2 ∣ 2 ^ (r - i) * 3 ^ i * c := by
          rw [hri, pow_succ]
          exact ⟨2 ^ (r - i - 1) * 3 ^ i * c, by ring⟩
        have hpos_prod : 0 < 2 ^ (r - i) * 3 ^ i * c := by positivity
        rcases heven_prod with ⟨q, hq⟩
        dsimp only [x] at hi_even
        rw [hval, hq] at hi_even
        omega
      · have hj_lt : i - r < e := by omega
        by_cases hj1 : i - r + 1 < e
        · have hstep : T^[i + 1] x = 2 ^ (e - (i - r + 1)) * y := by
            rw [show i + 1 = (i - r + 1) + r by omega, Function.iterate_add_apply, hTr]
            exact even_run e y (i - r + 1) (le_of_lt hj1)
          have hpos_exp : e - (i - r + 1) = (e - (i - r + 1) - 1) + 1 := by omega
          rw [hstep, hpos_exp, pow_succ, mul_right_comm] at hi1_odd
          omega
        · omega
    exact (Finset.card_le_card hsub).trans (by simp)
  have h472_x := h472 x (r + e) hx_pos
  have hlog_x : Nat.log 2 x ≤ r + Nat.log 2 c := by
    have hle : x ≤ 2 ^ r * c := Nat.sub_le _ _
    exact (Nat.log_mono_right hle).trans (le_of_eq (log_two_pow_mul r c hc_pos))
  set s : ℕ :=
    ((Finset.range (r + e)).filter
      (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card
  have hs2 : C * (s + 1) ≤ 2 * C := by
    have : s + 1 ≤ 2 := by omega
    calc
      C * (s + 1) ≤ C * 2 := Nat.mul_le_mul_left C this
      _ = 2 * C := Nat.mul_comm C 2
  have hmul : C * (s + 1) * (Nat.log 2 (r + e) + 1) ≤
      2 * C * (Nat.log 2 (r + e) + 1) := Nat.mul_le_mul_right _ hs2
  omega
