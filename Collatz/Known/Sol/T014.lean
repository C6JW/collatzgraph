import Collatz.Known.Tasks.T014
import Collatz.Known.Sol.T007
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! T014 (Korec). For `n ≤ x` with `2mn > x`, take `k = log₂ x`. With `a` odd steps among
the first `k`, `2^k T^k n = 3^a n + corr ≤ 3^a (n + 2^k)`, so `T^k n ≤ 4·3^a`; membership forces
`2^(kc) ≤ Q·3^(da)`, hence (using `3^(d(N+1)) ≤ 4^(cN)`) `(N+1)k ≤ 2N·a + E`. Such residues are
few by a Chernoff bound with weight `u = (M+2)/M` (`N = M+1`) and the entropy inequality
`(M+1)^(2M+2) < (M+2)^(M+2) M^M`. -/

namespace Collatz.Loop

open Real

theorem corr_add_le (n : ℕ) : ∀ k, corr n k + 2 ^ k ≤ 2 ^ k * 3 ^ oddCount T n k := by
  intro k
  induction k with
  | zero => simp [corr, oddCount]
  | succ k ih =>
    show (if T^[k] n % 2 = 1 then 3 * corr n k + 2 ^ k else corr n k) + 2 ^ (k + 1) ≤
      2 ^ (k + 1) * 3 ^ (oddCount T n k + T^[k] n % 2)
    rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with h | h
    · have ha : oddCount T n k + T^[k] n % 2 = oddCount T n k := by omega
      rw [if_neg (by omega), ha]
      have e : 2 ^ (k + 1) * 3 ^ oddCount T n k = 2 * (2 ^ k * 3 ^ oddCount T n k) := by ring
      have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    · have ha : oddCount T n k + T^[k] n % 2 = oddCount T n k + 1 := by omega
      rw [if_pos h, ha]
      have e : 2 ^ (k + 1) * 3 ^ (oddCount T n k + 1) = 6 * (2 ^ k * 3 ^ oddCount T n k) := by
        ring
      have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega

/-- Entropy inequality `(M+1)^(2M+2) < (M+2)^(M+2) · M^M`. -/
theorem entropy (M : ℕ) (hM : 1 ≤ M) :
    ((M : ℝ) + 1) ^ (2 * M + 2) < ((M : ℝ) + 2) ^ (M + 2) * (M : ℝ) ^ M := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  -- ((M+1)/M)^M < e
  have h1 : (((M : ℝ) + 1) / M) ^ M < exp 1 := by
    have hx : (1 : ℝ) / M ≠ 0 := by positivity
    have := Real.add_one_lt_exp hx
    have e1 : ((M : ℝ) + 1) / M = 1 / M + 1 := by
      rw [add_div, div_self hM0.ne', add_comm]
    rw [e1]
    calc (1 / (M : ℝ) + 1) ^ M < (exp (1 / M)) ^ M :=
          pow_lt_pow_left₀ this (by positivity) (by omega)
      _ = exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  -- e ≤ ((M+2)/(M+1))^(M+2)
  have h2 : exp 1 ≤ (((M : ℝ) + 2) / (M + 1)) ^ (M + 2) := by
    have hpos : (0 : ℝ) < ((M : ℝ) + 2) / (M + 1) := by positivity
    have hl := Real.one_sub_inv_le_log_of_pos hpos
    have e2 : ((M : ℝ) + 2) * (1 - (((M : ℝ) + 2) / (M + 1))⁻¹) = 1 := by
      rw [inv_div]; field_simp; ring
    have h3 : (1 : ℝ) ≤ ((M : ℝ) + 2) * log (((M : ℝ) + 2) / (M + 1)) := by
      have : (0 : ℝ) < (M : ℝ) + 2 := by positivity
      calc (1 : ℝ) = ((M : ℝ) + 2) * (1 - (((M : ℝ) + 2) / (M + 1))⁻¹) := e2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hl this.le
    calc exp 1 ≤ exp (((M : ℝ) + 2) * log (((M : ℝ) + 2) / (M + 1))) := Real.exp_le_exp.mpr h3
      _ = exp (log ((((M : ℝ) + 2) / (M + 1)) ^ (M + 2))) := by
          rw [Real.log_pow, Nat.cast_add, Nat.cast_ofNat]
      _ = _ := Real.exp_log (by positivity)
  have h4 := h1.trans_le h2
  rw [div_pow, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at h4
  calc ((M : ℝ) + 1) ^ (2 * M + 2) = ((M : ℝ) + 1) ^ M * ((M : ℝ) + 1) ^ (M + 2) := by
        rw [← pow_add]; congr 1; ring
    _ < ((M : ℝ) + 2) ^ (M + 2) * (M : ℝ) ^ M := h4

/-- Chernoff weight inequality: `(1+u)^(2M+2) < 4^(M+1) u^(M+2)` for `u = (M+2)/M`. -/
theorem weight_ineq (M : ℕ) (hM : 1 ≤ M) :
    (1 + ((M : ℝ) + 2) / M) ^ (2 * M + 2) < 4 ^ (M + 1) * (((M : ℝ) + 2) / M) ^ (M + 2) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h := entropy M hM
  have e1 : 1 + ((M : ℝ) + 2) / M = 2 * ((M : ℝ) + 1) / M := by field_simp; ring
  rw [e1, div_pow, div_pow, mul_pow]
  have e4 : (4 : ℝ) ^ (M + 1) = 2 ^ (2 * M + 2) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  rw [e4, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
  have e5 : (M : ℝ) ^ (2 * M + 2) = (M : ℝ) ^ M * (M : ℝ) ^ (M + 2) := by
    rw [← pow_add]; congr 1; ring
  rw [e5]
  have hp : (0 : ℝ) < 2 ^ (2 * M + 2) * (M : ℝ) ^ (M + 2) := by positivity
  calc 2 ^ (2 * M + 2) * ((M : ℝ) + 1) ^ (2 * M + 2) * (M : ℝ) ^ (M + 2)
      = (2 ^ (2 * M + 2) * (M : ℝ) ^ (M + 2)) * ((M : ℝ) + 1) ^ (2 * M + 2) := by ring
    _ < (2 ^ (2 * M + 2) * (M : ℝ) ^ (M + 2)) * (((M : ℝ) + 2) ^ (M + 2) * (M : ℝ) ^ M) :=
        mul_lt_mul_of_pos_left h hp
    _ = _ := by ring

/-- Membership: a large `n ≤ x` in the set has `(N+1) k ≤ 2N a + E` for its residue. -/
theorem bad_of_mem {c d m N E x n : ℕ} (hd : 0 < d)
    (hN : 3 ^ (d * (N + 1)) ≤ 4 ^ (c * N))
    (hE : ((2 * m) ^ c * 4 ^ d) ^ (2 * N) = E)
    (hx : 1 ≤ x) (hnx : n ≤ x) (hbig : x < 2 * m * n)
    (hS : ∀ k, n ^ c ≤ (T^[k] n) ^ d) :
    (N + 1) * Nat.log 2 x ≤ 2 * N * oddCount T (n % 2 ^ Nat.log 2 x) (Nat.log 2 x) + E := by
  set k := Nat.log 2 x with hk
  have hx2k : 2 ^ k ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hxk : x < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have ha : oddCount T (n % 2 ^ k) k = oddCount T n k :=
    oddCount_congr k ((T002_part1 k _ _).mpr (Nat.mod_mod _ _))
  rw [ha]
  set a := oddCount T n k with hadef
  have haff := T003_affine n k
  have hcorr := corr_add_le n k
  rw [← hadef] at haff hcorr
  -- T^k n ≤ 4·3^a
  have hT : T^[k] n ≤ 4 * 3 ^ a := by
    have h1 : 2 ^ k * T^[k] n ≤ 2 ^ k * (4 * 3 ^ a) := by
      have : n + 2 ^ k ≤ 4 * 2 ^ k := by rw [pow_succ] at hxk; omega
      calc 2 ^ k * T^[k] n = 3 ^ a * n + corr n k := haff
        _ ≤ 3 ^ a * n + 2 ^ k * 3 ^ a := by omega
        _ = 3 ^ a * (n + 2 ^ k) := by ring
        _ ≤ 3 ^ a * (4 * 2 ^ k) := Nat.mul_le_mul_left _ this
        _ = 2 ^ k * (4 * 3 ^ a) := by ring
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  set Q := (2 * m) ^ c * 4 ^ d with hQ
  have hkc : 2 ^ (k * c) ≤ Q * 3 ^ (d * a) := by
    have h1 : 2 ^ k ≤ 2 * m * n := by omega
    calc 2 ^ (k * c) = (2 ^ k) ^ c := by rw [pow_mul]
      _ ≤ (2 * m * n) ^ c := Nat.pow_le_pow_left h1 c
      _ = (2 * m) ^ c * n ^ c := by rw [mul_pow]
      _ ≤ (2 * m) ^ c * (T^[k] n) ^ d := Nat.mul_le_mul_left _ (hS k)
      _ ≤ (2 * m) ^ c * (4 * 3 ^ a) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT d)
      _ = Q * 3 ^ (d * a) := by rw [hQ, mul_pow 4, ← pow_mul, mul_comm a d]; ring
  by_contra hcon
  push_neg at hcon
  have h1 : 3 ^ (d * (2 * N * a + E + 1)) ≤ 3 ^ (d * ((N + 1) * k)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left d (by omega))
  have h2 : 3 ^ (d * ((N + 1) * k)) = (3 ^ (d * (N + 1))) ^ k := by rw [← pow_mul, mul_assoc]
  have h3 : (3 ^ (d * (N + 1))) ^ k ≤ (4 ^ (c * N)) ^ k := Nat.pow_le_pow_left hN k
  have h4 : (4 ^ (c * N)) ^ k = (2 ^ (k * c)) ^ (2 * N) := by
    rw [← pow_mul, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
  have h5 : (2 ^ (k * c)) ^ (2 * N) ≤ (Q * 3 ^ (d * a)) ^ (2 * N) := Nat.pow_le_pow_left hkc _
  have e1 : 3 ^ (d * (2 * N * a + E + 1)) = (3 ^ (d * a)) ^ (2 * N) * 3 ^ (d * (E + 1)) := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have h6 : (3 ^ (d * a)) ^ (2 * N) * 3 ^ (d * (E + 1)) ≤ (3 ^ (d * a)) ^ (2 * N) * E := by
    calc (3 ^ (d * a)) ^ (2 * N) * 3 ^ (d * (E + 1)) = 3 ^ (d * (2 * N * a + E + 1)) := e1.symm
      _ ≤ 3 ^ (d * ((N + 1) * k)) := h1
      _ = (3 ^ (d * (N + 1))) ^ k := h2
      _ ≤ (4 ^ (c * N)) ^ k := h3
      _ = (2 ^ (k * c)) ^ (2 * N) := h4
      _ ≤ (Q * 3 ^ (d * a)) ^ (2 * N) := h5
      _ = (3 ^ (d * a)) ^ (2 * N) * Q ^ (2 * N) := by ring
      _ = (3 ^ (d * a)) ^ (2 * N) * E := by rw [hE]
  have h7 : 3 ^ (d * (E + 1)) ≤ E := Nat.le_of_mul_le_mul_left h6 (by positivity)
  have h8 : E < 3 ^ (d * (E + 1)) := by
    calc E < 3 ^ E := Nat.lt_pow_self (by norm_num)
      _ ≤ 3 ^ (d * (E + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  omega

/-- Chernoff count of the bad residues. -/
theorem bad_count (M E k : ℕ) (hM : 1 ≤ M) :
    (((Finset.range (2 ^ k)).filter
        (fun r => (M + 2) * k ≤ 2 * (M + 1) * oddCount T r k + E)).card : ℝ) ^ (2 * M + 2) ≤
      (((M : ℝ) + 2) / M) ^ (E + 2 * M + 2) *
        ((1 + ((M : ℝ) + 2) / M) ^ (2 * M + 2) / (((M : ℝ) + 2) / M) ^ (M + 2)) ^ k := by
  set u : ℝ := ((M : ℝ) + 2) / M with hu
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hM0]; linarith
  have hu0 : 0 < u := by linarith
  set Bad := (Finset.range (2 ^ k)).filter
    (fun r => (M + 2) * k ≤ 2 * (M + 1) * oddCount T r k + E) with hBad
  set A0 := ((M + 2) * k - E) / (2 * (M + 1)) with hA0
  have hA0' : (M + 2) * k ≤ 2 * (M + 1) * A0 + 2 * (M + 1) + E := by
    have := Nat.lt_div_mul_add (a := (M + 2) * k - E) (b := 2 * (M + 1)) (by omega)
    rw [← hA0] at this
    have : A0 * (2 * (M + 1)) = 2 * (M + 1) * A0 := by ring
    omega
  have hcnt : (Bad.card : ℝ) * u ^ A0 ≤ (1 + u) ^ k := by
    calc (Bad.card : ℝ) * u ^ A0 = ∑ r ∈ Bad, u ^ A0 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ Bad, u ^ (oddCount T r k) := by
          apply Finset.sum_le_sum
          intro r hr
          rw [hBad, Finset.mem_filter] at hr
          apply pow_le_pow_right₀ hu1
          rw [hA0]
          apply Nat.div_le_of_le_mul
          omega
      _ ≤ ∑ r ∈ Finset.range (2 ^ k), u ^ (oddCount T r k) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = (1 + u) ^ k := weighted_sum u k
  have hB0 : (0 : ℝ) ≤ Bad.card := Nat.cast_nonneg _
  have hpow : ((Bad.card : ℝ) * u ^ A0) ^ (2 * M + 2) ≤ ((1 + u) ^ k) ^ (2 * M + 2) :=
    pow_le_pow_left₀ (by positivity) hcnt _
  have hup : u ^ ((M + 2) * k) ≤ u ^ (2 * (M + 1) * A0 + 2 * (M + 1) + E) :=
    pow_le_pow_right₀ hu1 hA0'
  have hpos : (0 : ℝ) < (u ^ (M + 2)) ^ k := by positivity
  have key : (Bad.card : ℝ) ^ (2 * M + 2) * (u ^ (M + 2)) ^ k ≤
      u ^ (E + 2 * M + 2) * ((1 + u) ^ (2 * M + 2)) ^ k := by
    calc (Bad.card : ℝ) ^ (2 * M + 2) * (u ^ (M + 2)) ^ k
        = (Bad.card : ℝ) ^ (2 * M + 2) * u ^ ((M + 2) * k) := by rw [← pow_mul]
      _ ≤ (Bad.card : ℝ) ^ (2 * M + 2) * u ^ (2 * (M + 1) * A0 + 2 * (M + 1) + E) :=
          mul_le_mul_of_nonneg_left hup (by positivity)
      _ = ((Bad.card : ℝ) * u ^ A0) ^ (2 * M + 2) * u ^ (E + 2 * M + 2) := by
          rw [mul_pow, ← pow_mul, mul_assoc ((Bad.card : ℝ) ^ (2 * M + 2)), ← pow_add]
          congr 2; ring
      _ ≤ ((1 + u) ^ k) ^ (2 * M + 2) * u ^ (E + 2 * M + 2) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = u ^ (E + 2 * M + 2) * ((1 + u) ^ (2 * M + 2)) ^ k := by
          rw [← pow_mul, ← pow_mul, mul_comm k]; ring
  rw [div_pow ((1 + u) ^ (2 * M + 2)), mul_div_assoc', le_div_iff₀ hpos]
  exact key

theorem T014_proved : T014_statement := by
  intro c d hd hcd m hm
  -- parameters
  obtain ⟨T0, hT0⟩ := geom_beats (3 ^ d) (4 ^ c) (3 ^ d) hcd
  set M := T0 + 1 with hMdef
  have hM : 1 ≤ M := by omega
  set N := M + 1 with hNdef
  have hN : 3 ^ (d * (N + 1)) ≤ 4 ^ (c * N) := by
    have := hT0 N (by omega)
    have e1 : 3 ^ (d * (N + 1)) = 3 ^ d * (3 ^ d) ^ N := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have e2 : 4 ^ (c * N) = (4 ^ c) ^ N := pow_mul 4 c N
    rw [e1, e2]; exact this.le
  set E := ((2 * m) ^ c * 4 ^ d) ^ (2 * N) with hE
  set u : ℝ := ((M : ℝ) + 2) / M with hu
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hu0 : 0 < u := by positivity
  set lam : ℝ := (1 + u) ^ (2 * M + 2) / (u ^ (M + 2)) / 4 ^ (M + 1) with hlam
  have hlam1 : lam < 1 := by
    rw [hlam, div_div, div_lt_one (by positivity)]
    have := weight_ineq M hM
    rw [← hu] at this
    linarith
  have hlam0 : 0 ≤ lam := by positivity
  set G : ℝ := (8 * m : ℝ) ^ (2 * M + 2) * u ^ (E + 2 * M + 2) with hG
  have hG0 : 0 < G := by positivity
  obtain ⟨K1, hK1⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hG0) hlam1
  refine ⟨2 ^ (K1 + 4 * m), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans Nat.one_le_two_pow hx
  set k := Nat.log 2 x with hk
  have hx2k : 2 ^ k ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hxk : x < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hkK : K1 + 4 * m ≤ k := by
    rw [hk]; exact Nat.le_log_of_pow_le (by norm_num) hx
  set Bad := (Finset.range (2 ^ k)).filter
    (fun r => (M + 2) * k ≤ 2 * (M + 1) * oddCount T r k + E) with hBad
  -- the bad residues are few: 8 m #Bad ≤ 2^k
  have hBsmall : 8 * m * Bad.card ≤ 2 ^ k := by
    have hb := bad_count M E k hM
    rw [← hu, ← hBad] at hb
    have e : (1 + u) ^ (2 * M + 2) / u ^ (M + 2) = lam * 4 ^ (M + 1) := by
      rw [hlam]; field_simp
    rw [e, mul_pow] at hb
    have hlk : lam ^ k ≤ lam ^ K1 := pow_le_pow_of_le_one hlam0 hlam1.le (by omega)
    have hlK : lam ^ K1 * G ≤ 1 := by
      have := mul_lt_mul_of_pos_right hK1 hG0
      rw [inv_mul_cancel₀ hG0.ne'] at this; exact this.le
    have h4 : ((4 : ℝ) ^ (M + 1)) ^ k = ((2 : ℝ) ^ k) ^ (2 * M + 2) := by
      rw [← pow_mul, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
    have hR : ((8 * m : ℝ) * Bad.card) ^ (2 * M + 2) ≤ ((2 : ℝ) ^ k) ^ (2 * M + 2) := by
      rw [mul_pow]
      calc (8 * m : ℝ) ^ (2 * M + 2) * (Bad.card : ℝ) ^ (2 * M + 2)
          ≤ (8 * m : ℝ) ^ (2 * M + 2) * (u ^ (E + 2 * M + 2) * (lam ^ k * ((4 : ℝ) ^ (M + 1)) ^ k)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = (lam ^ k * G) * ((4 : ℝ) ^ (M + 1)) ^ k := by rw [hG]; ring
        _ ≤ (lam ^ K1 * G) * ((4 : ℝ) ^ (M + 1)) ^ k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlk hG0.le) (by positivity)
        _ ≤ 1 * ((4 : ℝ) ^ (M + 1)) ^ k := mul_le_mul_of_nonneg_right hlK (by positivity)
        _ = ((2 : ℝ) ^ k) ^ (2 * M + 2) := by rw [one_mul, h4]
    have h8 : (0 : ℝ) ≤ 8 * m * Bad.card :=
      mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg m)) (Nat.cast_nonneg _)
    have h2k : (0 : ℝ) ≤ 2 ^ k := pow_nonneg zero_le_two k
    have := (pow_le_pow_iff_left₀ h8 h2k (Nat.succ_ne_zero (2 * M + 1))).mp hR
    have h' : ((8 * m * Bad.card : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]; exact_mod_cast this
    exact Nat.cast_le.mp h'
  have h4m : 4 * m ≤ 2 ^ k := by
    have : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  -- covering
  set S := {n : ℕ | n ≤ x ∧ ∀ k, n ^ c ≤ (T^[k] n) ^ d} with hS
  let F : Finset ℕ := Finset.range (x / (2 * m) + 1) ∪
    ((Bad ×ˢ Finset.range 2).image (fun p => p.1 + 2 ^ k * p.2))
  have hsub : S ⊆ (F : Set ℕ) := by
    rintro n ⟨hnx, hSn⟩
    simp only [F, Finset.coe_union, Finset.coe_range, Finset.coe_image, Set.mem_union,
      Set.mem_Iio, Set.mem_image, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    by_cases hsmall : 2 * m * n ≤ x
    · left
      have : n ≤ x / (2 * m) :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hsmall)
      omega
    · right
      push_neg at hsmall
      refine ⟨(n % 2 ^ k, n / 2 ^ k), ⟨?_, ?_⟩, Nat.mod_add_div n (2 ^ k)⟩
      · rw [hBad, Finset.mem_filter]
        refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
        have := bad_of_mem (c := c) (d := d) (m := m) (N := N) (E := E) hd hN hE.symm hx1 hnx
          hsmall hSn
        rw [← hk, hNdef] at this
        rw [show M + 2 = M + 1 + 1 by ring]
        exact this
      · simp only
        have : n < 2 ^ k * 2 := by rw [← pow_succ]; omega
        have := Nat.div_lt_of_lt_mul this
        exact this
  have hcardF : F.card ≤ x / (2 * m) + 1 + Bad.card * 2 := by
    calc F.card ≤ (Finset.range (x / (2 * m) + 1)).card +
          ((Bad ×ˢ Finset.range 2).image (fun p => p.1 + 2 ^ k * p.2)).card :=
          Finset.card_union_le _ _
      _ ≤ (x / (2 * m) + 1) + (Bad ×ˢ Finset.range 2).card := by
          rw [Finset.card_range]; exact Nat.add_le_add_left Finset.card_image_le _
      _ = x / (2 * m) + 1 + Bad.card * 2 := by rw [Finset.card_product, Finset.card_range]
  have hc : Set.ncard S ≤ x / (2 * m) + 1 + Bad.card * 2 :=
    (Set.ncard_le_ncard hsub (Finset.finite_toSet F)).trans
      ((Set.ncard_coe_finset F).le.trans hcardF)
  have hdiv : 2 * m * (x / (2 * m)) ≤ x := Nat.mul_div_le x (2 * m)
  have e1 : m * (x / (2 * m) + 1 + Bad.card * 2) =
      m * (x / (2 * m)) + m + 2 * (m * Bad.card) := by ring
  have e2 : 2 * m * (x / (2 * m)) = 2 * (m * (x / (2 * m))) := by ring
  have e3 : 8 * m * Bad.card = 8 * (m * Bad.card) := by ring
  have := Nat.mul_le_mul_left m hc
  rw [e1] at this
  rw [e2] at hdiv
  rw [e3] at hBsmall
  omega

end Collatz.Loop
