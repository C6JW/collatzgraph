import Collatz.S.S0320

/-!
# Pairwise-distinct rational CST barriers via 2-adic perturbation of one-run cycles

Start from the one-run rational cycle `(d0, x0)` of period `k` with `q` odd steps
followed by `k - q` even steps (`d0 = 2^k - 3^q`, `x0 = 3^q - 2^q`).
Scaling both by `L = 161` (odd, coprime to 3) and shifting `x = L * x0 - 2^k`
preserves all `k` parities and satisfies the exact invariant
  `(T3d d)^[j] x + 2^(k - j) * 3^(oddCount (T3d d0) x0 j) = L * (T3d d0)^[j] x0`
for every `j ≤ k`. Consequently:
- `(T3d d)^[0] x < ... < (T3d d)^[q] x` (all odd steps strictly increase),
- `(T3d d)^[q] x > ... > (T3d d)^[k] x > x` (all even steps halve down to `y_k = x + 2^k - 3^q`),
- every `y_i` for `i < q` is odd while every `y_j` for `q ≤ j < k` is even,
- and `y_k < y_1`, so `y_k` cannot equal any `y_i` with `1 ≤ i < q`.
Hence all `k + 1` orbit values in `[0, k]` are pairwise distinct.
-/

namespace Collatz.P.S0320Aux
open Collatz.D

private lemma exponents (B : ℕ) :
    ∃ q k : ℕ, 6 ≤ q ∧ q < k ∧ B < k ∧
      27 * 3 ^ q ≤ 20 * 2 ^ k ∧ 20 * 2 ^ k ≤ 29 * 3 ^ q := by
  induction B with
  | zero => exact ⟨6, 10, by decide⟩
  | succ B ih =>
    obtain ⟨q, k, hq, hk, hB, lo, hi⟩ := ih
    by_cases h : 8 * 2 ^ k ≤ 11 * 3 ^ q
    · refine ⟨q + 5, k + 8, by omega, by omega, by omega, ?_⟩
      rw [pow_add, pow_add]
      norm_num
      omega
    · refine ⟨q + 12, k + 19, by omega, by omega, by omega, ?_⟩
      rw [pow_add, pow_add]
      norm_num
      omega

private lemma gap11 (q : ℕ) (h : 6 ≤ q) : 11 * 2 ^ q < 3 ^ q := by
  induction q, h using Nat.le_induction with
  | base => decide
  | succ q _ ih => rw [pow_succ, pow_succ]; omega

private lemma denominator {q k : ℕ} (hq : 0 < q) (hk : 0 < k) (h : 3 ^ q < 2 ^ k) :
    (2 ^ k - 3 ^ q) % 2 = 1 ∧ (2 ^ k - 3 ^ q) % 3 ≠ 0 := by
  have a : 3 ^ q % 2 = 1 := by
    clear h hq
    induction q with
    | zero => decide
    | succ q ih => rw [pow_succ]; omega
  have b : 2 ^ k % 3 ≠ 0 := by
    clear h hk
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have c : 2 ^ k % 2 = 0 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [pow_succ]; omega
  have e : 3 ^ q % 3 = 0 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [pow_succ]; omega
  omega

private lemma rising {x d q c : ℕ} (hd : d % 2 = 1) (h : x + d = 2 ^ q * c)
    (i : ℕ) (hi : i ≤ q) :
    (T3d d)^[i] x + d = 2 ^ (q - i) * (3 ^ i * c) ∧
    oddCount (T3d d) x i = i := by
  induction i with
  | zero => simp [h, oddCount]
  | succ i ih =>
    obtain ⟨eq, oc⟩ := ih (by omega)
    rw [show q - i = q - (i + 1) + 1 by omega, pow_succ', mul_assoc] at eq
    have ho : (T3d d)^[i] x % 2 = 1 := by omega
    have step : 2 * ((T3d d)^[i + 1] x + d) = 3 * ((T3d d)^[i] x + d) := by
      rw [Function.iterate_succ_apply']
      generalize (T3d d)^[i] x = y at ho ⊢
      simp [T3d, ho]
      omega
    refine ⟨?_, by rw [oddCount, oc, ho]⟩
    rw [eq] at step
    rw [pow_succ' 3]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [step]
    ring

private lemma falling {x d q r : ℕ}
    (h : (T3d d)^[q] x = 2 ^ r * x) (ho : oddCount (T3d d) x q = q)
    (j : ℕ) (hj : j ≤ r) :
    (T3d d)^[q + j] x = 2 ^ (r - j) * x ∧
    oddCount (T3d d) x (q + j) = q := by
  induction j with
  | zero => simpa using And.intro h ho
  | succ j ih =>
    obtain ⟨eq, oc⟩ := ih (by omega)
    rw [show r - j = r - (j + 1) + 1 by omega, pow_succ', mul_assoc] at eq
    rw [← add_assoc, oddCount, oc, Function.iterate_succ_apply', eq]
    simp [T3d]

/-- Scaling `(d0, x0)` by odd `L` and subtracting `2^k` from `L * x0` preserves
all parities for `j < k` and satisfies an exact linear-power invariant for `j ≤ k`. -/
private lemma shift_invariant {d0 x0 k L : ℕ} (hd0 : d0 % 2 = 1) (hL : L % 2 = 1)
    (hge : 2 ^ k ≤ L * x0) :
    ∀ j ≤ k,
      (T3d (L * d0))^[j] (L * x0 - 2 ^ k) + 2 ^ (k - j) * 3 ^ (oddCount (T3d d0) x0 j) =
        L * (T3d d0)^[j] x0 ∧
      oddCount (T3d (L * d0)) (L * x0 - 2 ^ k) j = oddCount (T3d d0) x0 j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [oddCount, Nat.sub_add_cancel hge]
  | succ j ih =>
    intro hj
    obtain ⟨heq, hoc⟩ := ih (by omega)
    have hpow : 2 ^ (k - j) = 2 * 2 ^ (k - (j + 1)) := by
      rw [show k - j = (k - (j + 1)) + 1 by omega, pow_succ']
    set y := (T3d (L * d0))^[j] (L * x0 - 2 ^ k)
    set y0 := (T3d d0)^[j] x0
    set a := oddCount (T3d d0) x0 j
    have hpar : y % 2 = y0 % 2 := by
      have h1 : (y + 2 * (2 ^ (k - (j + 1)) * 3 ^ a)) % 2 = (L * y0) % 2 := by
        rw [← mul_assoc, ← hpow, heq]
      rw [Nat.add_mul_mod_self_left, Nat.mul_mod, hL] at h1
      omega
    have hoc' : oddCount (T3d (L * d0)) (L * x0 - 2 ^ k) (j + 1) =
        oddCount (T3d d0) x0 (j + 1) := by
      rw [oddCount, oddCount, hoc]
      exact congrArg (a + ·) hpar
    refine ⟨?_, hoc'⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', oddCount]
    change T3d (L * d0) y + 2 ^ (k - (j + 1)) * 3 ^ (a + y0 % 2) = L * T3d d0 y0
    by_cases hy0 : y0 % 2 = 0
    · have hy : y % 2 = 0 := by omega
      simp only [T3d, hy, hy0, ↓reduceIte, add_zero]
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      have h2y : 2 * (y / 2) = y := by omega
      have h2y0 : 2 * (y0 / 2) = y0 := by omega
      calc
        2 * (y / 2 + 2 ^ (k - (j + 1)) * 3 ^ a)
            = 2 * (y / 2) + (2 * 2 ^ (k - (j + 1))) * 3 ^ a := by ring
        _ = y + 2 ^ (k - j) * 3 ^ a := by rw [h2y, ← hpow]
        _ = L * y0 := heq
        _ = L * (2 * (y0 / 2)) := by rw [h2y0]
        _ = 2 * (L * (y0 / 2)) := by ring
    · have hy0' : y0 % 2 = 1 := by omega
      have hy : y % 2 = 1 := by omega
      have hyne : y % 2 ≠ 0 := by omega
      simp only [T3d, hyne, hy0', ↓reduceIte]
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      have hLd0 : (L * d0) % 2 = 1 := by rw [Nat.mul_mod, hL, hd0]
      have h2y : 2 * ((3 * y + L * d0) / 2) = 3 * y + L * d0 := by omega
      have h2y0 : 2 * ((3 * y0 + d0) / 2) = 3 * y0 + d0 := by omega
      calc
        2 * ((3 * y + L * d0) / 2 + 2 ^ (k - (j + 1)) * 3 ^ (a + 1))
            = 2 * ((3 * y + L * d0) / 2) + 3 * (2 * 2 ^ (k - (j + 1)) * 3 ^ a) := by
              rw [pow_succ]; ring
        _ = 3 * y + L * d0 + 3 * (2 ^ (k - j) * 3 ^ a) := by rw [h2y, ← hpow]
        _ = 3 * (y + 2 ^ (k - j) * 3 ^ a) + L * d0 := by ring
        _ = 3 * (L * y0) + L * d0 := by rw [heq]
        _ = L * (3 * y0 + d0) := by ring
        _ = L * (2 * ((3 * y0 + d0) / 2)) := by rw [h2y0]
        _ = 2 * (L * ((3 * y0 + d0) / 2)) := by ring

end Collatz.P.S0320Aux

open Collatz.P.S0320Aux Collatz.D in
theorem Collatz.P.S0320 : Collatz.S.S0320 := by
  intro B
  obtain ⟨q, k, hq, hk, hB, lo, hi⟩ := exponents (B + 2)
  have hg : 11 * 2 ^ q < 3 ^ q := gap11 q hq
  have hpos3 : 0 < 3 ^ q := by positivity
  have cross : 3 ^ q < 2 ^ k := by omega
  let d0 := 2 ^ k - 3 ^ q
  let x0 := 3 ^ q - 2 ^ q
  let r := k - q
  let c := 2 ^ r - 1
  obtain ⟨hd0, hm0⟩ := denominator (by omega : 0 < q) (by omega : 0 < k) cross
  have qr : q + r = k := by unfold r; omega
  have he : 2 ^ k = 2 ^ q * 2 ^ r := by rw [← pow_add, qr]
  have hc : c + 1 = 2 ^ r := Nat.sub_add_cancel (by change 0 < 2 ^ r; positivity)
  have eq0 : x0 + d0 = 2 ^ q * c := by
    have t := congrArg (fun a => 2 ^ q * a) hc
    change 2 ^ q * (c + 1) = 2 ^ q * 2 ^ r at t
    rw [mul_add, mul_one, ← he] at t
    unfold x0 d0
    omega
  have top0 : (T3d d0)^[q] x0 = 2 ^ r * x0 := by
    have t := (rising hd0 eq0 q le_rfl).1
    rw [Nat.sub_self, pow_zero, one_mul] at t
    have a : x0 + 2 ^ q = 3 ^ q := by unfold x0; omega
    have u := congrArg (fun v => v * 2 ^ r) a
    change (x0 + 2 ^ q) * 2 ^ r = 3 ^ q * 2 ^ r at u
    rw [add_mul, ← he, mul_comm x0, ← hc, mul_add, mul_one, hc] at u
    change (T3d d0)^[q] x0 + d0 = 3 ^ q * c at t
    unfold d0 at t ⊢
    omega
  have hrise0 := rising hd0 eq0
  have hfall0 := falling top0 (hrise0 q le_rfl).2
  have hret0 : (T3d d0)^[k] x0 = x0 := by
    have t := (hfall0 r le_rfl).1
    rw [qr, Nat.sub_self, pow_zero, one_mul] at t
    exact t
  have hoc0_k : oddCount (T3d d0) x0 k = q := by
    have t := (hfall0 r le_rfl).2
    rw [qr] at t
    exact t
  -- Scale by L = 161 and shift by -2^k
  let L : ℕ := 161
  let d := L * d0
  let x := L * x0 - 2 ^ k
  have hL2 : L % 2 = 1 := by decide
  have hd : d % 2 = 1 := by unfold d; rw [Nat.mul_mod, hL2, hd0]
  have hm : d % 3 ≠ 0 := by unfold d L; omega
  have h2dx : 2 * d ≤ x := by
    unfold d x L d0 x0
    omega
  have hge : 2 ^ k ≤ L * x0 := by
    unfold L x0
    omega
  have hx_lt_3d : x < 3 * d := by
    unfold d x L d0 x0
    omega
  have hinv : ∀ j ≤ k,
      (T3d d)^[j] x + 2 ^ (k - j) * 3 ^ (oddCount (T3d d0) x0 j) = L * (T3d d0)^[j] x0 ∧
      oddCount (T3d d) x j = oddCount (T3d d0) x0 j :=
    shift_invariant hd0 hL2 hge
  -- Parity of every iterate in [0, k)
  have hodd : ∀ i, i < q → (T3d d)^[i] x % 2 = 1 := by
    intro i hi
    have h1 := (hinv (i + 1) (by omega)).2
    have h2 := (hinv i (by omega)).2
    have h3 := (hrise0 (i + 1) (by omega)).2
    have h4 := (hrise0 i (by omega)).2
    rw [oddCount, h2, h3, h4] at h1
    omega
  have heven : ∀ i, q ≤ i → i < k → (T3d d)^[i] x % 2 = 0 := by
    intro i hqi hik
    have h1 := (hinv (i + 1) (by omega)).2
    have h2 := (hinv i (by omega)).2
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hqi
    have h3 := (hfall0 (l + 1) (by omega)).2
    have h4 := (hfall0 l (by omega)).2
    rw [← add_assoc] at h3
    rw [oddCount, h2, h3, h4] at h1
    omega
  -- Value at step k is strictly greater than x
  have hyk_eq : (T3d d)^[k] x + 3 ^ q = x + 2 ^ k := by
    have h1 := (hinv k le_rfl).1
    rw [Nat.sub_self, pow_zero, one_mul, hoc0_k, hret0] at h1
    have h2 : x + 2 ^ k = L * x0 := Nat.sub_add_cancel hge
    omega
  have hx_lt_yk : x < (T3d d)^[k] x := by omega
  -- Strictly increasing on [0, q]
  have hinc_step : ∀ i, i < q → (T3d d)^[i] x < (T3d d)^[i + 1] x := by
    intro i hi
    have ho := hodd i hi
    rw [Function.iterate_succ_apply']
    have hdpos : 0 < d := by unfold d L d0; omega
    generalize (T3d d)^[i] x = y at ho ⊢
    simp [T3d, ho]
    omega
  have hinc : ∀ i j, i < j → j ≤ q → (T3d d)^[i] x < (T3d d)^[j] x := by
    intro i j hij hjq
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : i = j
      · subst h; exact hinc_step i (by omega)
      · exact (ih (by omega) (by omega)).trans (hinc_step j (by omega))
  -- Exact powers of 2 on [q, k]: y_(k - m) = 2^m * y_k
  have hpow2_down : ∀ m, m ≤ r → (T3d d)^[k - m] x = 2 ^ m * (T3d d)^[k] x := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm'
      have hprev := ih (by omega)
      have hev := heven (k - (m + 1)) (by omega) (by omega)
      have hstep : (T3d d)^[k - m] x = (T3d d)^[k - (m + 1)] x / 2 := by
        rw [show k - m = (k - (m + 1)) + 1 by omega, Function.iterate_succ_apply']
        simp [T3d, hev]
      rw [hprev] at hstep
      rw [pow_succ', mul_assoc]
      omega
  have hdec : ∀ i j, q ≤ i → i < j → j ≤ k → (T3d d)^[j] x < (T3d d)^[i] x := by
    intro i j hqi hij hjk
    have hi_eq := hpow2_down (k - i) (by omega)
    have hj_eq := hpow2_down (k - j) (by omega)
    rw [Nat.sub_sub_self (by omega)] at hi_eq
    rw [Nat.sub_sub_self (by omega)] at hj_eq
    rw [hi_eq, hj_eq]
    have hyk_pos : 0 < (T3d d)^[k] x := by omega
    have hlt : 2 ^ (k - j) < 2 ^ (k - i) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    exact Nat.mul_lt_mul_of_pos_right hlt hyk_pos
  -- y_k < y_1 so y_k cannot collide with y_i for 1 ≤ i < q
  have hyk_lt_y1 : (T3d d)^[k] x < (T3d d)^[1] x := by
    have h1 := (hinv 1 (by omega)).1
    have hoc0_1 : oddCount (T3d d0) x0 1 = 1 := (hrise0 1 (by omega)).2
    rw [hoc0_1, pow_one] at h1
    have hx0_odd : x0 % 2 = 1 := by
      have h := hoc0_1
      simp [oddCount] at h
      exact h
    have hT0 : 2 * (T3d d0 x0) = 3 * x0 + d0 := by
      simp [T3d, hx0_odd]
      omega
    have hpow1 : 2 * 2 ^ (k - 1) = 2 ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h2y1 : 2 * (T3d d)^[1] x + 3 * 2 ^ k = L * (3 * x0 + d0) := by
      have h1' : 2 * ((T3d d)^[1] x + 2 ^ (k - 1) * 3) = 2 * (L * T3d d0 x0) :=
        congrArg (2 * ·) h1
      have hL_T0 : 2 * (L * T3d d0 x0) = L * (3 * x0 + d0) := by
        rw [← hT0]; ring
      rw [hL_T0] at h1'
      linarith [hpow1]
    have h2yk : (T3d d)^[k] x + 3 ^ q = L * x0 := by
      have hsub : x + 2 ^ k = L * x0 := Nat.sub_add_cancel hge
      omega
    unfold L x0 d0 at h2y1
    unfold L x0 at h2yk
    omega
  -- Assemble all 9 conjuncts of S0320
  refine ⟨d, x, k, hd, hm, by omega, h2dx, ?_, ?_, ?_, ?_, ?_⟩
  · have h3 : 3 ≤ k ^ 15 := le_trans (by omega : 3 ≤ k) (Nat.le_self_pow (by decide) _)
    exact hx_lt_3d.trans_le (by rw [mul_comm 3 d]; exact Nat.mul_le_mul_left d h3)
  · rw [(hinv k le_rfl).2, hoc0_k]
    exact cross
  · intro j hj
    rw [(hinv j (by omega)).2]
    by_cases h : j ≤ q
    · rw [(hrise0 j h).2]
      exact Nat.pow_le_pow_left (by decide) _
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (by omega : q ≤ j)
      rw [(hfall0 l (by omega)).2]
      have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hj
      rw [pow_succ] at hle
      omega
  · intro j hj
    by_cases h : j ≤ q
    · rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hpos
      · simp
      · exact (hinc 0 j hpos h).le
    · rcases eq_or_lt_of_le hj with rfl | hlt
      · exact hx_lt_yk.le
      · exact (hx_lt_yk.trans (hdec j k (by omega) hlt le_rfl)).le
  · intro i j hij hjk
    by_cases hjq : j ≤ q
    · exact (hinc i j hij hjq).ne
    · by_cases hqi : q ≤ i
      · exact (hdec i j hqi hij hjk).ne'
      · by_cases hjk' : j < k
        · have ho := hodd i (by omega)
          have hev := heven j (by omega) hjk'
          omega
        · have hj_eq : j = k := by omega
          subst hj_eq
          rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
          · exact hx_lt_yk.ne
          · have h1i : (T3d d)^[1] x ≤ (T3d d)^[i] x := by
              rcases eq_or_lt_of_le (by omega : 1 ≤ i) with rfl | h1lt
              · exact le_rfl
              · exact (hinc 1 i h1lt (by omega)).le
            exact (hyk_lt_y1.trans_le h1i).ne'
