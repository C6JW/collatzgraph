import Collatz.S.S0428

namespace Collatz.P.S0428Aux

open Collatz

private lemma oddCount_le (n k : ℕ) : oddCount T n k ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [oddCount]
    have hmod : T^[k] n % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    omega

private lemma oddCount_mono (n : ℕ) {a b : ℕ} (h : a ≤ b) :
    oddCount T n a ≤ oddCount T n b := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero h
    rw [ha]
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have hab : a ≤ b := Nat.lt_succ_iff.mp hlt
      rw [oddCount]
      exact Nat.le_trans (ih hab) (Nat.le_add_right _ _)

private lemma two_T_even {y : ℕ} (h : y % 2 = 0) : 2 * T y = y := by
  unfold T; rw [ite_eq_left h]; omega

private lemma two_T_odd {y : ℕ} (h : y % 2 = 1) : 2 * T y = 3 * y + 1 := by
  unfold T; rw [ite_eq_right (by omega)]; omega

private lemma oddCount_pos {n K j : ℕ} (hn : 2 ≤ n) (hjK : j ≤ K)
    (hnd : ∀ t, t ≤ K → n ≤ T^[t] n) (hcon : 3 ^ oddCount T n j < 2 ^ j) :
    0 < oddCount T n j := by
  by_contra h0
  have ha0 : oddCount T n j = 0 := by omega
  have hj_pos : 1 ≤ j := by
    by_contra hj0
    have hjz : j = 0 := by omega
    simp [hjz, oddCount] at hcon
  have h1 : oddCount T n 1 ≤ oddCount T n j := oddCount_mono n hj_pos
  rw [ha0] at h1
  have hmod : n % 2 = 0 := by
    have : oddCount T n 1 = n % 2 := by simp [oddCount]
    omega
  have hT1 : T^[1] n = n / 2 := by
    simp [T, hmod]
  have hle1 : n ≤ T^[1] n := hnd 1 (Nat.le_trans hj_pos hjK)
  rw [hT1] at hle1
  omega

private lemma step_bound (n K k : ℕ) (hk : k ≤ K) (hnd : ∀ t, t ≤ K → n ≤ T^[t] n) :
    2 ^ k * (3 * n) ^ oddCount T n k * T^[k] n ≤
      3 ^ oddCount T n k * (3 * n + 1) ^ oddCount T n k * n := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hk)
    rw [Function.iterate_succ_apply', oddCount]
    rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with h | h
    · have hT := two_T_even h
      rw [h, Nat.add_zero, pow_succ]
      calc
        2 ^ k * 2 * (3 * n) ^ oddCount T n k * T (T^[k] n)
            = 2 ^ k * (3 * n) ^ oddCount T n k * (2 * T (T^[k] n)) := by ring
        _ = 2 ^ k * (3 * n) ^ oddCount T n k * T^[k] n := by rw [hT]
        _ ≤ 3 ^ oddCount T n k * (3 * n + 1) ^ oddCount T n k * n := ih'
    · have hT := two_T_odd h
      have hy : n ≤ T^[k] n := hnd k (Nat.le_of_succ_le hk)
      have hstep : 3 * n * (3 * T^[k] n + 1) ≤ 3 * T^[k] n * (3 * n + 1) := by
        nlinarith
      rw [h, pow_succ, pow_succ, pow_succ, pow_succ]
      calc
        2 ^ k * 2 * ((3 * n) ^ oddCount T n k * (3 * n)) * T (T^[k] n)
            = 2 ^ k * (3 * n) ^ oddCount T n k * (3 * n * (2 * T (T^[k] n))) := by ring
        _ = 2 ^ k * (3 * n) ^ oddCount T n k * (3 * n * (3 * T^[k] n + 1)) := by rw [hT]
        _ ≤ 2 ^ k * (3 * n) ^ oddCount T n k * (3 * T^[k] n * (3 * n + 1)) :=
            Nat.mul_le_mul_left _ hstep
        _ = 3 * (3 * n + 1) * (2 ^ k * (3 * n) ^ oddCount T n k * T^[k] n) := by ring
        _ ≤ 3 * (3 * n + 1) * (3 ^ oddCount T n k * (3 * n + 1) ^ oddCount T n k * n) :=
            Nat.mul_le_mul_left _ ih'
        _ = 3 ^ oddCount T n k * 3 * ((3 * n + 1) ^ oddCount T n k * (3 * n + 1)) * n := by ring

private lemma bern_le (B m : ℕ) (hm : m ≤ B) :
    (B + 1) ^ m * (B - m) ≤ B ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (Nat.le_of_succ_le hm)
    have hstep : (B + 1) * (B - (m + 1)) ≤ B * (B - m) := by
      have h1 : B - m = (B - (m + 1)) + 1 := by omega
      have hd : B - (m + 1) ≤ B := Nat.sub_le B (m + 1)
      rw [h1]
      calc
        (B + 1) * (B - (m + 1)) = B * (B - (m + 1)) + (B - (m + 1)) := by ring
        _ ≤ B * (B - (m + 1)) + B := Nat.add_le_add_left hd _
        _ = B * (B - (m + 1) + 1) := by ring
    calc
      (B + 1) ^ (m + 1) * (B - (m + 1))
          = (B + 1) ^ m * ((B + 1) * (B - (m + 1))) := by rw [pow_succ]; ring
      _ ≤ (B + 1) ^ m * (B * (B - m)) := Nat.mul_le_mul_left _ hstep
      _ = B * ((B + 1) ^ m * (B - m)) := by ring
      _ ≤ B * B ^ (m + 1) := Nat.mul_le_mul_left _ ih'
      _ = B ^ (m + 2) := by rw [pow_succ]; ring

private lemma bern_two (B m : ℕ) (hB : 0 < B) (hm : 2 * m ≤ B) :
    (B + 1) ^ m ≤ 2 * B ^ m := by
  have h1 := bern_le B m (by omega)
  have h2 : B ≤ 2 * (B - m) := by omega
  have hmul : (B + 1) ^ m * B ≤ 2 * B ^ m * B := by
    calc
      (B + 1) ^ m * B ≤ (B + 1) ^ m * (2 * (B - m)) := Nat.mul_le_mul_left _ h2
      _ = 2 * ((B + 1) ^ m * (B - m)) := by ring
      _ ≤ 2 * B ^ (m + 1) := Nat.mul_le_mul_left _ h1
      _ = 2 * B ^ m * B := by rw [pow_succ]; ring
  exact Nat.le_of_mul_le_mul_right hmul hB

private lemma not_gt_aux {n K j j' : ℕ} (hn : 2 ≤ n) (hK : K ^ 2 ≤ n)
    (hnd : ∀ t, t ≤ K → n ≤ T^[t] n) (hjK : j ≤ K) (hj'K : j' ≤ K)
    (hcon : 3 ^ oddCount T n j < 2 ^ j) (hcon' : 3 ^ oddCount T n j' < 2 ^ j')
    (hgt : j' * oddCount T n j < j * oddCount T n j') : False := by
  set a := oddCount T n j
  set a' := oddCount T n j'
  have ha_pos : 0 < a := oddCount_pos hn hjK hnd hcon
  have hsb := step_bound n K j hjK hnd
  have hnj : n ≤ T^[j] n := hnd j hjK
  have h1 : 2 ^ j * (3 * n) ^ a * n ≤ 3 ^ a * (3 * n + 1) ^ a * n := by
    exact le_trans (Nat.mul_le_mul_left _ hnj) hsb
  have h2 : 2 ^ j * (3 * n) ^ a ≤ 3 ^ a * (3 * n + 1) ^ a :=
    Nat.le_of_mul_le_mul_right h1 (by omega)
  have hpow : 2 ^ (j * a') * (3 * n) ^ (a * a') ≤ 3 ^ (a * a') * (3 * n + 1) ^ (a * a') := by
    calc
      2 ^ (j * a') * (3 * n) ^ (a * a')
          = (2 ^ j) ^ a' * ((3 * n) ^ a) ^ a' := by rw [pow_mul, pow_mul]
      _ = (2 ^ j * (3 * n) ^ a) ^ a' := (mul_pow _ _ _).symm
      _ ≤ (3 ^ a * (3 * n + 1) ^ a) ^ a' := Nat.pow_le_pow_left h2 a'
      _ = (3 ^ a) ^ a' * ((3 * n + 1) ^ a) ^ a' := mul_pow _ _ _
      _ = 3 ^ (a * a') * (3 * n + 1) ^ (a * a') := by rw [← pow_mul, ← pow_mul]
  have h3lt : 3 ^ (a' * a) < 2 ^ (j' * a) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left hcon' ha_pos.ne'
  have h2mul : 2 * 3 ^ (a * a') < 2 ^ (j * a') := by
    have hpow2 : 2 ^ (j' * a + 1) ≤ 2 ^ (j * a') :=
      Nat.pow_le_pow_right (by decide) hgt
    rw [pow_succ, mul_comm (2 ^ (j' * a)) 2] at hpow2
    have h3eq : a * a' = a' * a := Nat.mul_comm a a'
    rw [h3eq]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h3lt (by decide)) hpow2
  have hstrict : 2 * 3 ^ (a * a') * (3 * n) ^ (a * a') <
      3 ^ (a * a') * (3 * n + 1) ^ (a * a') := by
    have hpos3n : 0 < (3 * n) ^ (a * a') := by positivity
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h2mul hpos3n) hpow
  have hcancel : 2 * (3 * n) ^ (a * a') < (3 * n + 1) ^ (a * a') := by
    have hstrict' : 3 ^ (a * a') * (2 * (3 * n) ^ (a * a')) <
        3 ^ (a * a') * (3 * n + 1) ^ (a * a') := by
      have : 3 ^ (a * a') * (2 * (3 * n) ^ (a * a')) =
          2 * 3 ^ (a * a') * (3 * n) ^ (a * a') := by ring
      rw [this]
      exact hstrict
    exact Nat.lt_of_mul_lt_mul_left hstrict'
  have ha_le : a ≤ K := le_trans (oddCount_le n j) hjK
  have ha'_le : a' ≤ K := le_trans (oddCount_le n j') hj'K
  have hprod : a * a' ≤ n := by
    calc
      a * a' ≤ K * K := Nat.mul_le_mul ha_le ha'_le
      _ = K ^ 2 := by ring
      _ ≤ n := hK
  have hbern := bern_two (3 * n) (a * a') (by omega) (by omega)
  omega

end Collatz.P.S0428Aux

open Collatz Collatz.P.S0428Aux in
theorem Collatz.P.S0428 : Collatz.S.S0428 := by
  intro n K j j' hn hK hnd hjK hj'K hcon hcon'
  rcases lt_trichotomy (j * oddCount T n j') (j' * oddCount T n j) with hlt | heq | hgt
  · exact False.elim (not_gt_aux hn hK hnd hj'K hjK hcon' hcon hlt)
  · exact heq
  · exact False.elim (not_gt_aux hn hK hnd hjK hj'K hcon hcon' hgt)
