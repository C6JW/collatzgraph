import Collatz.S.S0389
import Collatz.P.S0125
import Collatz.P.S0365

namespace Collatz.P.S0389Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.P.S0125Aux Collatz.P.S0365Aux

private lemma poly_two_pow : ∀ k : ℕ, poly (2 ^ k) = X ^ k
  | 0 => by simp
  | k + 1 => by rw [pow_succ', poly_double, poly_two_pow k, pow_succ']

private lemma poly_foldl_xor : ∀ (l : List ℕ) (acc : ℕ),
    poly (l.foldl (· ^^^ ·) acc) = poly acc + (l.map poly).sum
  | [], acc => by simp
  | a :: t, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [poly_foldl_xor t (acc ^^^ a), poly_xor]
    ring

private lemma list_range_map_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ n : ℕ, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, list_range_map_sum f n]

private lemma poly_surj_aux : ∀ n : ℕ, ∀ Q : R, Q.natDegree ≤ n → ∃ q : ℕ, poly q = Q
  | 0, Q, hdeg => by
    have hQ := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    rw [hQ]
    have hc0 : Q.coeff 0 = 0 ∨ Q.coeff 0 = 1 := by
      generalize Q.coeff 0 = x
      fin_cases x
      · left; rfl
      · right; rfl
    rcases hc0 with h | h <;> rw [h]
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  | n + 1, Q, hdeg => by
    have hdiv_deg : Q.divX.natDegree ≤ n := by
      by_cases h0 : Q.divX = 0
      · rw [h0, Polynomial.natDegree_zero]; omega
      · have hXmul : (X * Q.divX).natDegree = 1 + Q.divX.natDegree := by
          rw [Polynomial.natDegree_mul (Polynomial.X_ne_zero (R := ZMod 2)) h0,
            Polynomial.natDegree_X]
        have hlt : (C (Q.coeff 0)).natDegree < (X * Q.divX).natDegree := by
          rw [Polynomial.natDegree_C, hXmul]; omega
        have hQdeg : Q.natDegree = 1 + Q.divX.natDegree := by
          conv_lhs => rw [← Polynomial.X_mul_divX_add Q]
          rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hXmul]
        omega
    obtain ⟨r, hr⟩ := poly_surj_aux n Q.divX hdiv_deg
    refine ⟨(Q.coeff 0).val + 2 * r, ?_⟩
    have hval : (Q.coeff 0).val < 2 := ZMod.val_lt (Q.coeff 0)
    have hdiv : ((Q.coeff 0).val + 2 * r) / 2 = r := by omega
    have hmod : (((Q.coeff 0).val + 2 * r : ℕ) : ZMod 2) = Q.coeff 0 := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
      have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
      rw [h2, zero_mul, add_zero]
    rw [S0125Aux.expand, hdiv, hmod, hr]
    exact (add_comm _ _).trans (Polynomial.X_mul_divX_add Q)

private lemma poly_surj (Q : R) : ∃ q : ℕ, poly q = Q :=
  poly_surj_aux Q.natDegree Q le_rfl

private lemma CLG_pos_and_deg_even' {m n : ℕ} (hn : 0 < n) (he : n % 2 = 0) :
    0 < CLG m n ∧ (poly (CLG m n)).natDegree + 1 = (poly n).natDegree := by
  have hP : X * poly (CLG m n) = poly n := step_even he
  have hne : poly n ≠ 0 := poly_ne_zero_of_pos hn
  have hne' : poly (CLG m n) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hP; exact hne hP.symm
  have hpos : 0 < CLG m n := by
    by_contra h0
    have : CLG m n = 0 := by omega
    rw [this, poly_zero] at hne'; exact hne' rfl
  have hdeg := congrArg Polynomial.natDegree hP
  rw [Polynomial.natDegree_mul (Polynomial.X_ne_zero (R := ZMod 2)) hne',
    Polynomial.natDegree_X] at hdeg
  exact ⟨hpos, by omega⟩

private lemma CLG_pos_and_deg_odd' {m n : ℕ} (hm : m % 2 = 1) (hm3 : 3 ≤ m)
    (hn : 0 < n) (ho : n % 2 = 1) :
    0 < CLG m n ∧ (poly (CLG m n)).natDegree + 1 = (poly n).natDegree + (poly m).natDegree := by
  have hP : X * poly (CLG m n) = poly m * poly n + 1 := step_odd hm ho
  have hne_n : poly n ≠ 0 := poly_ne_zero_of_pos hn
  have hne_m : poly m ≠ 0 := poly_ne_zero_of_pos (by omega)
  have hd_ge : 1 ≤ (poly m).natDegree := by
    rw [poly_natDegree_eq_log m (by omega)]
    exact Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 1 ≤ m)
  have hmul_deg : (poly m * poly n).natDegree = (poly m).natDegree + (poly n).natDegree :=
    Polynomial.natDegree_mul hne_m hne_n
  have hlt1 : (1 : R).natDegree < (poly m * poly n).natDegree := by
    rw [Polynomial.natDegree_one, hmul_deg]; omega
  have hrhs_deg : (poly m * poly n + 1).natDegree = (poly m).natDegree + (poly n).natDegree := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt1, hmul_deg]
  have hrhs_ne : poly m * poly n + 1 ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hrhs_deg; omega
  have hne' : poly (CLG m n) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hP; exact hrhs_ne hP.symm
  have hpos : 0 < CLG m n := by
    by_contra h0
    have : CLG m n = 0 := by omega
    rw [this, poly_zero] at hne'; exact hne' rfl
  have hdeg := congrArg Polynomial.natDegree hP
  rw [Polynomial.natDegree_mul (Polynomial.X_ne_zero (R := ZMod 2)) hne',
    Polynomial.natDegree_X, hrhs_deg] at hdeg
  exact ⟨hpos, by omega⟩

private lemma CLG_iter_deg' {m : ℕ} (hm : m % 2 = 1) (hm3 : 3 ≤ m) (y : ℕ) (hy : 0 < y) :
    ∀ k : ℕ, 0 < (CLG m)^[k] y ∧
      (poly ((CLG m)^[k] y)).natDegree + k =
        (poly y).natDegree + (poly m).natDegree * oddCnt m y k
  | 0 => ⟨hy, by simp [oddCnt]⟩
  | k + 1 => by
    obtain ⟨hpos, hdeg⟩ := CLG_iter_deg' hm hm3 y hy k
    rw [Function.iterate_succ_apply']
    unfold oddCnt at hdeg ⊢
    rw [Finset.range_add_one, Finset.filter_insert]
    rcases Nat.mod_two_eq_zero_or_one ((CLG m)^[k] y) with he | ho
    · obtain ⟨hpos', hdeg'⟩ := CLG_pos_and_deg_even' (m := m) hpos he
      have hne : ¬ ((CLG m)^[k] y % 2 = 1) := by omega
      simp only [hne, ↓reduceIte]
      exact ⟨hpos', by omega⟩
    · obtain ⟨hpos', hdeg'⟩ := CLG_pos_and_deg_odd' hm hm3 hpos ho
      have hmem : k ∉ (Finset.range k).filter (fun i => (CLG m)^[i] y % 2 = 1) := by simp
      simp only [ho, ↓reduceIte, Finset.card_insert_of_notMem hmem]
      refine ⟨hpos', ?_⟩
      rw [Nat.mul_succ]
      omega

private lemma oddCnt_succ_even (m n k : ℕ) (he : (CLG m)^[k] n % 2 = 0) :
    oddCnt m n (k + 1) = oddCnt m n k := by
  unfold oddCnt
  rw [Finset.range_add_one, Finset.filter_insert]
  have hne : ¬ ((CLG m)^[k] n % 2 = 1) := by omega
  simp [hne]

private lemma oddCnt_succ_odd (m n k : ℕ) (ho : (CLG m)^[k] n % 2 = 1) :
    oddCnt m n (k + 1) = oddCnt m n k + 1 := by
  unfold oddCnt
  rw [Finset.range_add_one, Finset.filter_insert]
  have hmem : k ∉ (Finset.range k).filter (fun i => (CLG m)^[i] n % 2 = 1) := by simp
  simp [ho, Finset.card_insert_of_notMem hmem]

private lemma oddCnt_mono (m n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    oddCnt m n a ≤ oddCnt m n b := by
  unfold oddCnt
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))

private lemma oddCnt_lt_of_odd (m n : ℕ) {i k : ℕ} (hik : i < k) (ho : (CLG m)^[i] n % 2 = 1) :
    oddCnt m n i + 1 ≤ oddCnt m n k := by
  rw [← oddCnt_succ_odd m n i ho]
  exact oddCnt_mono m n (Nat.succ_le_of_lt hik)

private lemma oddCnt_le (m n k : ℕ) : oddCnt m n k ≤ k := by
  unfold oddCnt
  calc
    ((Finset.range k).filter (fun i => (CLG m)^[i] n % 2 = 1)).card
        ≤ (Finset.range k).card := Finset.card_filter_le _ _
    _ = k := Finset.card_range k

private lemma iter_linear_eq {m n : ℕ} (hm : m % 2 = 1) :
    ∀ k : ℕ, X ^ k * poly ((CLG m)^[k] n) =
      (poly m) ^ (oddCnt m n k) * poly n +
      ∑ i ∈ Finset.range k,
        if (CLG m)^[i] n % 2 = 1 then
          (poly m) ^ (oddCnt m n k - 1 - oddCnt m n i) * X ^ i
        else 0
  | 0 => by simp [oddCnt]
  | k + 1 => by
    have ih := iter_linear_eq (n := n) hm k
    rw [Function.iterate_succ_apply']
    rcases Nat.mod_two_eq_zero_or_one ((CLG m)^[k] n) with he | ho
    · have hcnt := oddCnt_succ_even m n k he
      have hne : ¬ ((CLG m)^[k] n % 2 = 1) := by omega
      calc
        X ^ (k + 1) * poly (CLG m ((CLG m)^[k] n))
            = X ^ k * (X * poly (CLG m ((CLG m)^[k] n))) := by ring
        _ = X ^ k * poly ((CLG m)^[k] n) := by rw [step_even he]
        _ = (poly m) ^ (oddCnt m n k) * poly n +
              ∑ i ∈ Finset.range k,
                if (CLG m)^[i] n % 2 = 1 then
                  (poly m) ^ (oddCnt m n k - 1 - oddCnt m n i) * X ^ i
                else 0 := ih
        _ = (poly m) ^ (oddCnt m n (k + 1)) * poly n +
              ∑ i ∈ Finset.range (k + 1),
                if (CLG m)^[i] n % 2 = 1 then
                  (poly m) ^ (oddCnt m n (k + 1) - 1 - oddCnt m n i) * X ^ i
                else 0 := by
          rw [hcnt, Finset.sum_range_succ, ite_eq_right hne, add_zero]
    · have hcnt := oddCnt_succ_odd m n k ho
      have hmul_sum : poly m * (∑ i ∈ Finset.range k,
          if (CLG m)^[i] n % 2 = 1 then
            (poly m) ^ (oddCnt m n k - 1 - oddCnt m n i) * X ^ i
          else 0) =
          ∑ i ∈ Finset.range k,
            if (CLG m)^[i] n % 2 = 1 then
              (poly m) ^ (oddCnt m n (k + 1) - 1 - oddCnt m n i) * X ^ i
            else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        split_ifs with hio
        · have hlt := oddCnt_lt_of_odd m n (Finset.mem_range.mp hi) hio
          have hexp : oddCnt m n (k + 1) - 1 - oddCnt m n i =
              (oddCnt m n k - 1 - oddCnt m n i) + 1 := by omega
          rw [hexp, pow_succ']
          ring
        · simp
      calc
        X ^ (k + 1) * poly (CLG m ((CLG m)^[k] n))
            = X ^ k * (X * poly (CLG m ((CLG m)^[k] n))) := by ring
        _ = X ^ k * (poly m * poly ((CLG m)^[k] n) + 1) := by rw [step_odd hm ho]
        _ = poly m * (X ^ k * poly ((CLG m)^[k] n)) + X ^ k := by ring
        _ = poly m * ((poly m) ^ (oddCnt m n k) * poly n +
              ∑ i ∈ Finset.range k,
                if (CLG m)^[i] n % 2 = 1 then
                  (poly m) ^ (oddCnt m n k - 1 - oddCnt m n i) * X ^ i
                else 0) + X ^ k := by rw [ih]
        _ = (poly m) ^ (oddCnt m n (k + 1)) * poly n +
              (poly m * (∑ i ∈ Finset.range k,
                if (CLG m)^[i] n % 2 = 1 then
                  (poly m) ^ (oddCnt m n k - 1 - oddCnt m n i) * X ^ i
                else 0) + X ^ k) := by
          rw [hcnt, pow_succ']; ring
        _ = (poly m) ^ (oddCnt m n (k + 1)) * poly n +
              ∑ i ∈ Finset.range (k + 1),
                if (CLG m)^[i] n % 2 = 1 then
                  (poly m) ^ (oddCnt m n (k + 1) - 1 - oddCnt m n i) * X ^ i
                else 0 := by
          rw [hmul_sum, Finset.sum_range_succ, ite_eq_left ho]
          have hzero : oddCnt m n (k + 1) - 1 - oddCnt m n k = 0 := by omega
          rw [hzero, pow_zero, one_mul]

private lemma dvd_pow_add_pow_char2 (a b : R) : ∀ k : ℕ, (a + b) ∣ (a ^ k + b ^ k)
  | 0 => by
    simp only [pow_zero]
    rw [char_two_add_self]
    exact dvd_zero _
  | k + 1 => by
    obtain ⟨q, hq⟩ := dvd_pow_add_pow_char2 a b k
    refine ⟨a ^ k + b * q, ?_⟩
    have h2 : ∀ x : R, x + x = 0 := char_two_add_self
    calc
      a ^ (k + 1) + b ^ (k + 1)
          = a ^ (k + 1) + b * a ^ k + (b * a ^ k + b ^ (k + 1)) := by
            have := h2 (b * a ^ k); linear_combination -this
      _ = (a + b) * a ^ k + b * (a ^ k + b ^ k) := by ring
      _ = (a + b) * a ^ k + b * ((a + b) * q) := by rw [hq]
      _ = (a + b) * (a ^ k + b * q) := by ring

end Collatz.P.S0389Aux

open Polynomial Collatz.D.CarryLessGeneral Collatz.P.S0125Aux Collatz.P.S0365Aux Collatz.P.S0389Aux in
theorem Collatz.P.S0389 : Collatz.S.S0389 := by
  intro m n p hm hm3 hn hp hcyc
  set d := Nat.log 2 m
  set l := m - 2 ^ d
  set a := oddCnt m n p
  set M := Nat.log 2 n + d * p
  have hm_pos : 0 < m := by omega
  have hpow_le : 2 ^ d ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : m < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) m
  have hl_lt : l < 2 ^ d := by
    have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    omega
  have hm_eq : 2 ^ d + l = m := by omega
  have hpoly_m : poly m = X ^ d + poly l := by
    rw [← hm_eq, poly_two_pow_add d l hl_lt]
  have hpoly_l : poly l = poly m + X ^ d := by
    have h2 := char_two_add_self (X ^ d)
    rw [hpoly_m]
    linear_combination -h2
  -- Exact balance: p = d * a
  have hdeg_p := (CLG_iter_deg' hm hm3 n hn p).2
  rw [hcyc, poly_natDegree_eq_log m hm_pos] at hdeg_p
  have hbal : p = d * a := by
    change (poly n).natDegree + p = (poly n).natDegree + d * a at hdeg_p
    omega
  -- Linear cycle equation: ((poly m)^a + X^p) * poly n = ∑_{i < p, odd} (poly m)^(a - 1 - a_i) * X^i
  have hlin := iter_linear_eq (n := n) hm p
  rw [hcyc] at hlin
  have hsum_eq :
      ∑ i ∈ Finset.range p,
        (if (CLG m)^[i] n % 2 = 1 then
          (poly m) ^ (a - 1 - oddCnt m n i) * X ^ i
        else 0) = ((poly m) ^ a + X ^ p) * poly n := by
    have h2 := char_two_add_self ((poly m) ^ a * poly n)
    linear_combination -hlin - h2
  -- poly l divides (poly m)^a + X^p
  have hdvd_lhs : poly l ∣ ((poly m) ^ a + X ^ p) * poly n := by
    apply dvd_mul_of_dvd_left
    rw [hpoly_l, hbal, pow_mul]
    exact dvd_pow_add_pow_char2 (poly m) (X ^ d) a
  -- Therefore poly l divides ∑_{i < p, odd} (poly m)^(a - 1 - a_i) * X^i
  have hdvd_sum1 : poly l ∣
      ∑ i ∈ Finset.range p,
        (if (CLG m)^[i] n % 2 = 1 then
          (poly m) ^ (a - 1 - oddCnt m n i) * X ^ i
        else 0) := by
    rw [hsum_eq]; exact hdvd_lhs
  -- Difference between (poly m)^k and (X^d)^k is divisible by poly l
  have hdvd_diff : poly l ∣
      ∑ i ∈ Finset.range p,
        (if (CLG m)^[i] n % 2 = 1 then
          ((poly m) ^ (a - 1 - oddCnt m n i) + (X ^ d) ^ (a - 1 - oddCnt m n i)) * X ^ i
        else 0) := by
    apply Finset.dvd_sum
    intro i _
    split_ifs
    · apply dvd_mul_of_dvd_left
      rw [hpoly_l]
      exact dvd_pow_add_pow_char2 (poly m) (X ^ d) (a - 1 - oddCnt m n i)
    · exact dvd_zero _
  -- Adding the two sums (char 2) cancels (poly m)^(...)
  have hsum_cancel :
      (∑ i ∈ Finset.range p,
        (if (CLG m)^[i] n % 2 = 1 then
          (poly m) ^ (a - 1 - oddCnt m n i) * X ^ i
        else 0)) +
      (∑ i ∈ Finset.range p,
        (if (CLG m)^[i] n % 2 = 1 then
          ((poly m) ^ (a - 1 - oddCnt m n i) + (X ^ d) ^ (a - 1 - oddCnt m n i)) * X ^ i
        else 0)) =
      ∑ i ∈ Finset.range p,
        (if (CLG m)^[i] n % 2 = 1 then
          X ^ (d * (a - 1 - oddCnt m n i) + i)
        else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs
    · have h2 := char_two_add_self ((poly m) ^ (a - 1 - oddCnt m n i) * X ^ i)
      rw [← pow_mul, pow_add]
      linear_combination h2
    · simp
  have hdvd_sum2 : poly l ∣
      ∑ i ∈ Finset.range p,
        (if (CLG m)^[i] n % 2 = 1 then
          X ^ (d * (a - 1 - oddCnt m n i) + i)
        else 0) := by
    rw [← hsum_cancel]
    exact dvd_add hdvd_sum1 hdvd_diff
  -- Multiply by X^(d * (p - a + 1)) to match M - Nat.log 2 ((CLG m)^[i] n)
  set c := d * (p - a + 1)
  have hdvd_S : poly l ∣
      ∑ i ∈ Finset.range p,
        (if (CLG m)^[i] n % 2 = 1 then
          X ^ (M - Nat.log 2 ((CLG m)^[i] n))
        else 0) := by
    have hmul : (X : R) ^ c * (∑ i ∈ Finset.range p,
        (if (CLG m)^[i] n % 2 = 1 then
          X ^ (d * (a - 1 - oddCnt m n i) + i)
        else 0)) =
        ∑ i ∈ Finset.range p,
          (if (CLG m)^[i] n % 2 = 1 then
            X ^ (M - Nat.log 2 ((CLG m)^[i] n))
          else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs with hio
      · rw [← pow_add]
        congr 1
        have hlt := oddCnt_lt_of_odd m n (Finset.mem_range.mp hi) hio
        have hap : a ≤ p := oddCnt_le m n p
        obtain ⟨hpos_i, hdeg_i⟩ := CLG_iter_deg' hm hm3 n hn i
        rw [poly_natDegree_eq_log _ hpos_i, poly_natDegree_eq_log n hn,
          poly_natDegree_eq_log m hm_pos] at hdeg_i
        change Nat.log 2 ((CLG m)^[i] n) + i = Nat.log 2 n + d * oddCnt m n i at hdeg_i
        dsimp only [c, M]
        have h1 : d * (p - a + 1) + (d * (a - 1 - oddCnt m n i) + i) =
            d * (p - oddCnt m n i) + i := by
          have : (p - a + 1) + (a - 1 - oddCnt m n i) = p - oddCnt m n i := by omega
          calc
            d * (p - a + 1) + (d * (a - 1 - oddCnt m n i) + i)
                = d * ((p - a + 1) + (a - 1 - oddCnt m n i)) + i := by ring
            _ = d * (p - oddCnt m n i) + i := by rw [this]
        have h2 : d * (p - oddCnt m n i) + d * oddCnt m n i = d * p := by
          rw [← mul_add, Nat.sub_add_cancel (by omega)]
        omega
      · simp
    rw [← hmul]
    exact dvd_mul_of_dvd_right hdvd_sum2 ((X : R) ^ c)
  -- Connect the RHS list foldl to the Finset sum via poly
  set rhs := ((List.range p).map (fun i =>
    if (CLG m)^[i] n % 2 = 1 then
      2 ^ (M - Nat.log 2 ((CLG m)^[i] n))
    else 0)).foldl (· ^^^ ·) 0
  have hpoly_rhs : poly rhs =
      ∑ i ∈ Finset.range p,
        (if (CLG m)^[i] n % 2 = 1 then
          X ^ (M - Nat.log 2 ((CLG m)^[i] n))
        else 0) := by
    dsimp only [rhs]
    rw [poly_foldl_xor, poly_zero, zero_add, List.map_map, list_range_map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply]
    split_ifs
    · exact poly_two_pow _
    · exact poly_zero
  rw [← hpoly_rhs] at hdvd_S
  obtain ⟨Q, hQ⟩ := hdvd_S
  obtain ⟨q, hq⟩ := poly_surj Q
  refine ⟨q, poly_inj ?_⟩
  rw [poly_mul, hq, ← hQ]
