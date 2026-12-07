import Collatz.S.S0046
import Collatz.P.S0007

namespace Collatz.P.S0046Aux

open Collatz

theorem T_even {x : ℕ} (h : x % 2 = 0) : T x = x / 2 := by
  unfold T; rw [if_pos h]

theorem T_odd {x : ℕ} (h : x % 2 ≠ 0) : T x = (3 * x + 1) / 2 := by
  unfold T; rw [if_neg h]

theorem farey_gap (k1 a1 k2 a2 k a : ℕ)
    (h1 : 2 ^ k1 ≤ 3 ^ a1) (h2 : 3 ^ a2 < 2 ^ k2) (hdet : k2 * a1 = k1 * a2 + 1)
    (hk : 3 ^ a < 2 ^ k) (hsum : k < k1 + k2) :
    2 ^ k2 * 3 ^ a ≤ 2 ^ k * 3 ^ a2 := by
  have ha1_pos : 0 < a1 := by
    by_contra h0
    have : a1 = 0 := by omega
    subst this; omega
  have hlt1 : k1 * a < k * a1 := by
    have hpow : 2 ^ (k1 * a) < 2 ^ (k * a1) := by
      calc 2 ^ (k1 * a) = (2 ^ k1) ^ a := by rw [pow_mul]
        _ ≤ (3 ^ a1) ^ a := Nat.pow_le_pow_left h1 a
        _ = (3 ^ a) ^ a1 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ k) ^ a1 := Nat.pow_lt_pow_left hk ha1_pos.ne'
        _ = 2 ^ (k * a1) := by rw [pow_mul]
    by_contra hge
    have : 2 ^ (k * a1) ≤ 2 ^ (k1 * a) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hle2 : k2 * a ≤ k * a2 := by
    by_contra hgt
    set u := k * a1 - k1 * a
    set v := k2 * a - k * a2
    have hu : 1 ≤ u := by omega
    have hv : 1 ≤ v := by omega
    have hcomb : k2 * u + k1 * v = k := by
      have h1' : k1 * a + u = k * a1 := by omega
      have h2' : k * a2 + v = k2 * a := by omega
      have hlin : k2 * (k1 * a + u) + k1 * (k * a2 + v) =
          k2 * (k * a1) + k1 * (k2 * a) := by rw [h1', h2']
      have hdet' : k2 * (k * a1) = k * (k1 * a2) + k := by
        calc k2 * (k * a1) = k * (k2 * a1) := by ring
          _ = k * (k1 * a2 + 1) := by rw [hdet]
          _ = k * (k1 * a2) + k := by ring
      nlinarith
    have hbig : k1 + k2 ≤ k2 * u + k1 * v := by nlinarith
    omega
  set u := k * a1 - k1 * a
  set w := k * a2 - k2 * a
  have hu : 1 ≤ u := by omega
  have hku : k + k1 * w = k2 * u := by
    have h1' : k1 * a + u = k * a1 := by omega
    have h2' : k2 * a + w = k * a2 := by omega
    have hdet' : k2 * (k * a1) = k * (k1 * a2) + k := by
      calc k2 * (k * a1) = k * (k2 * a1) := by ring
        _ = k * (k1 * a2 + 1) := by rw [hdet]
        _ = k * (k1 * a2) + k := by ring
    nlinarith
  have hau : a + a1 * w = a2 * u := by
    have h1' : k1 * a + u = k * a1 := by omega
    have h2' : k2 * a + w = k * a2 := by omega
    have hdet' : a2 * (k1 * a) + a = a * (k2 * a1) := by
      calc a2 * (k1 * a) + a = a * (k1 * a2 + 1) := by ring
        _ = a * (k2 * a1) := by rw [hdet]
    nlinarith
  obtain ⟨u', hu'⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
  have hp1 : 3 ^ (a2 * u') ≤ 2 ^ (k2 * u') := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left h2.le u'
  have hp2 : 2 ^ (k1 * w) ≤ 3 ^ (a1 * w) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left h1 w
  have hmul : (2 ^ k2 * 3 ^ a) * (2 ^ (k1 * w) * 3 ^ (a2 * u')) ≤
      (2 ^ k * 3 ^ a2) * (2 ^ (k1 * w) * 3 ^ (a2 * u')) := by
    calc (2 ^ k2 * 3 ^ a) * (2 ^ (k1 * w) * 3 ^ (a2 * u'))
        = (2 ^ k2 * 3 ^ (a2 * u')) * (2 ^ (k1 * w) * 3 ^ a) := by ring
      _ ≤ (2 ^ k2 * 2 ^ (k2 * u')) * (3 ^ (a1 * w) * 3 ^ a) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1) (Nat.mul_le_mul_right _ hp2)
      _ = 2 ^ (k2 * u) * 3 ^ (a + a1 * w) := by
          rw [hu', Nat.mul_add, Nat.mul_one, Nat.add_comm (k2 * u') k2, pow_add,
            Nat.add_comm a (a1 * w), pow_add]
      _ = 2 ^ (k + k1 * w) * 3 ^ (a2 * u) := by rw [hku, hau]
      _ = (2 ^ k * 3 ^ a2) * (2 ^ (k1 * w) * 3 ^ (a2 * u')) := by
          rw [pow_add, hu', Nat.mul_add, Nat.mul_one, Nat.add_comm (a2 * u') a2, pow_add]
          ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

theorem power_bound (x m a : ℕ) (ha : m + a < x) :
    (x + 1) ^ (a + 1) * m < x ^ (a + 1) * (m + (a + 1)) := by
  induction a with
  | zero =>
    simp only [Nat.add_zero, zero_add, pow_one] at *
    nlinarith
  | succ a ih =>
    have prev := ih (by omega)
    have step : (m + (a + 1)) * (x + 1) ≤ x * (m + (a + 1 + 1)) := by nlinarith
    calc (x + 1) ^ (a + 1 + 1) * m
        = ((x + 1) ^ (a + 1) * m) * (x + 1) := by rw [pow_succ]; ring
      _ < (x ^ (a + 1) * (m + (a + 1))) * (x + 1) :=
          Nat.mul_lt_mul_of_pos_right prev (by omega)
      _ = x ^ (a + 1) * ((m + (a + 1)) * (x + 1)) := by ring
      _ ≤ x ^ (a + 1) * (x * (m + (a + 1 + 1))) := Nat.mul_le_mul_left _ step
      _ = x ^ (a + 1 + 1) * (m + (a + 1 + 1)) := by rw [pow_succ]; ring

theorem bound_n_of_gap {n a k c : ℕ} (ha : 1 ≤ a) (hgap : 3 ^ a * (c + 1) ≤ 2 ^ k * c)
    (hfail : 2 ^ k * n ^ a ≤ (3 * n + 1) ^ a) :
    3 * n ≤ (c + 1) * a := by
  by_contra hgt
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have hlt := power_bound (3 * n) (c * (a' + 1)) a' (by nlinarith)
  have hmul : (3 * n) ^ (a' + 1) * (c * (a' + 1) + (a' + 1)) ≤
      (3 * n + 1) ^ (a' + 1) * (c * (a' + 1)) := by
    calc (3 * n) ^ (a' + 1) * (c * (a' + 1) + (a' + 1))
        = (3 ^ (a' + 1) * (c + 1)) * ((a' + 1) * n ^ (a' + 1)) := by rw [mul_pow]; ring
      _ ≤ (2 ^ k * c) * ((a' + 1) * n ^ (a' + 1)) := Nat.mul_le_mul_right _ hgap
      _ = (2 ^ k * n ^ (a' + 1)) * (c * (a' + 1)) := by ring
      _ ≤ (3 * n + 1) ^ (a' + 1) * (c * (a' + 1)) := Nat.mul_le_mul_right _ hfail
  omega

def dropsWithinB (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < n)
  | fuel + 1, x =>
    if x < n then true
    else if x % 2 = 0 then dropsWithinB n fuel (x / 2)
    else dropsWithinB n fuel ((3 * x + 1) / 2)

theorem dropsWithinB_sound (n : ℕ) : ∀ fuel j,
    dropsWithinB n fuel (T^[j] n) = true → ∃ i, i ≤ j + fuel ∧ T^[i] n < n
  | 0, j, h => by
    simp only [dropsWithinB, decide_eq_true_eq] at h
    exact ⟨j, by omega, h⟩
  | fuel + 1, j, h => by
    unfold dropsWithinB at h
    by_cases hlt : T^[j] n < n
    · exact ⟨j, by omega, hlt⟩
    · rw [if_neg hlt] at h
      have hiter : T^[j + 1] n = T (T^[j] n) := Function.iterate_succ_apply' T j n
      by_cases hev : T^[j] n % 2 = 0
      · rw [if_pos hev] at h
        have hT : T (T^[j] n) = T^[j] n / 2 := T_even hev
        obtain ⟨i, hi, hilt⟩ := dropsWithinB_sound n fuel (j + 1) (by rw [hiter, hT]; exact h)
        exact ⟨i, by omega, hilt⟩
      · rw [if_neg hev] at h
        have hT : T (T^[j] n) = (3 * T^[j] n + 1) / 2 := T_odd hev
        obtain ⟨i, hi, hilt⟩ := dropsWithinB_sound n fuel (j + 1) (by rw [hiter, hT]; exact h)
        exact ⟨i, by omega, hilt⟩

def drops3Mod4 (fuel : ℕ) : ℕ → Bool
  | 0 => dropsWithinB 3 fuel 3
  | q + 1 => drops3Mod4 fuel q && dropsWithinB (4 * (q + 1) + 3) fuel (4 * (q + 1) + 3)

theorem drops3Mod4_sound (fuel : ℕ) : ∀ Q, drops3Mod4 fuel Q = true →
    ∀ q, q ≤ Q → ∃ i, i ≤ fuel ∧ T^[i] (4 * q + 3) < 4 * q + 3
  | 0, h, q, hq => by
    have : q = 0 := by omega
    subst this
    obtain ⟨i, hi, hilt⟩ := dropsWithinB_sound 3 fuel 0 (by simpa [drops3Mod4] using h)
    exact ⟨i, by omega, hilt⟩
  | Q + 1, h, q, hq => by
    simp only [drops3Mod4, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge q (Q + 1) with hlt | hge
    · exact drops3Mod4_sound fuel Q h.1 q (by omega)
    · have : q = Q + 1 := by omega
      subst this
      obtain ⟨i, hi, hilt⟩ := dropsWithinB_sound (4 * (Q + 1) + 3) fuel 0 (by simpa using h.2)
      exact ⟨i, by omega, hilt⟩

theorem drops_mod4_3_16212 :
    ∀ q, q ≤ 4052 → ∃ i, i ≤ 105 ∧ T^[i] (4 * q + 3) < 4 * q + 3 :=
  drops3Mod4_sound 105 4052 (by decide +kernel)

def cstB (n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, x, p2, p3 =>
    if x < n then true
    else if p2 ≤ p3 then
      if x % 2 = 0 then cstB n fuel (x / 2) (2 * p2) p3
      else cstB n fuel ((3 * x + 1) / 2) (2 * p2) (3 * p3)
    else false

theorem cstB_sound (n : ℕ) : ∀ fuel j,
    cstB n fuel (T^[j] n) (2 ^ j) (3 ^ oddCount T n j) = true →
    ∀ k, j ≤ k → 3 ^ oddCount T n k < 2 ^ k → ∃ i, i ≤ k ∧ T^[i] n < n
  | 0, _, h, _, _, _ => by simp [cstB] at h
  | fuel + 1, j, h, k, hjk, hk => by
    unfold cstB at h
    by_cases hlt : T^[j] n < n
    · exact ⟨j, hjk, hlt⟩
    · rw [if_neg hlt] at h
      by_cases hle : 2 ^ j ≤ 3 ^ oddCount T n j
      · rw [if_pos hle] at h
        have hjk1 : j + 1 ≤ k := by
          by_contra hnot
          have hjeq : j = k := by omega
          subst hjeq
          omega
        have hiter : T^[j + 1] n = T (T^[j] n) := Function.iterate_succ_apply' T j n
        have hp2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
        by_cases hev : T^[j] n % 2 = 0
        · rw [if_pos hev] at h
          have hT : T (T^[j] n) = T^[j] n / 2 := T_even hev
          have hodd : oddCount T n (j + 1) = oddCount T n j := by simp [oddCount, hev]
          have h' : cstB n fuel (T^[j + 1] n) (2 ^ (j + 1)) (3 ^ oddCount T n (j + 1)) = true := by
            rw [hiter, hT, hp2, hodd]
            exact h
          exact cstB_sound n fuel (j + 1) h' k hjk1 hk
        · rw [if_neg hev] at h
          have hT : T (T^[j] n) = (3 * T^[j] n + 1) / 2 := T_odd hev
          have hmod1 : T^[j] n % 2 = 1 := by omega
          have hodd : oddCount T n (j + 1) = oddCount T n j + 1 := by simp [oddCount, hmod1]
          have hp3 : 3 ^ (oddCount T n j + 1) = 3 * 3 ^ oddCount T n j := by
            rw [pow_succ, mul_comm]
          have h' : cstB n fuel (T^[j + 1] n) (2 ^ (j + 1)) (3 ^ oddCount T n (j + 1)) = true := by
            rw [hiter, hT, hp2, hodd, hp3]
            exact h
          exact cstB_sound n fuel (j + 1) h' k hjk1 hk
      · rw [if_neg hle] at h
        simp at h

def cst3Mod4 (fuel : ℕ) : ℕ → Bool
  | 0 => cstB 3 fuel 3 1 1
  | q + 1 => cst3Mod4 fuel q && cstB (4 * (q + 1) + 3) fuel (4 * (q + 1) + 3) 1 1

theorem cst3Mod4_sound (fuel : ℕ) : ∀ Q, cst3Mod4 fuel Q = true →
    ∀ q k, q ≤ Q → 3 ^ oddCount T (4 * q + 3) k < 2 ^ k →
      ∃ i, i ≤ k ∧ T^[i] (4 * q + 3) < 4 * q + 3
  | 0, h, q, k, hq, hk => by
    have : q = 0 := by omega
    subst this
    have h0 : cstB 3 fuel (T^[0] 3) (2 ^ 0) (3 ^ oddCount T 3 0) = true := by
      simpa [cst3Mod4, oddCount] using h
    exact cstB_sound 3 fuel 0 h0 k (Nat.zero_le k) hk
  | Q + 1, h, q, k, hq, hk => by
    simp only [cst3Mod4, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge q (Q + 1) with hlt | hge
    · exact cst3Mod4_sound fuel Q h.1 q k (by omega) hk
    · have : q = Q + 1 := by omega
      subst this
      have h0 : cstB (4 * (Q + 1) + 3) fuel (T^[0] (4 * (Q + 1) + 3)) (2 ^ 0)
          (3 ^ oddCount T (4 * (Q + 1) + 3) 0) = true := by
        simpa [oddCount] using h.2
      exact cstB_sound (4 * (Q + 1) + 3) fuel 0 h0 k (Nat.zero_le k) hk

theorem cst_mod4_3_2757 :
    ∀ q k, q ≤ 688 → 3 ^ oddCount T (4 * q + 3) k < 2 ^ k →
      ∃ i, i ≤ k ∧ T^[i] (4 * q + 3) < 4 * q + 3 :=
  cst3Mod4_sound 84 688 (by decide +kernel)

theorem h_f1 : 2 ^ 84 ≤ 3 ^ 53 := by decide
theorem h_f2 : 3 ^ 200 < 2 ^ 317 := by decide
theorem h_f3 : 3 ^ 200 * 193 ≤ 2 ^ 317 * 192 := by decide
theorem h_f4 : 2 ^ 400 < 3 ^ 253 := by decide
theorem h_g2 : 3 ^ 41 < 2 ^ 65 := by decide
theorem h_g3 : 3 ^ 41 * 88 ≤ 2 ^ 65 * 87 := by decide
theorem h_g4 : 2 ^ 149 < 3 ^ 95 := by decide

end Collatz.P.S0046Aux

open Collatz Collatz.P.S0046Aux in
theorem Collatz.P.S0046 : Collatz.S.S0046 := by
  intro h41 hdrop n k hn hk hpow
  by_cases hev : n % 2 = 0
  · have hk1 : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      simp [oddCount] at hpow
    refine ⟨1, hk1, ?_⟩
    simp only [Function.iterate_one, T_even hev]
    omega
  · by_cases hmod4 : n % 4 = 1
    · have hk2 : 2 ≤ k := by
        by_contra hklt
        have hcases : k = 0 ∨ k = 1 := by omega
        rcases hcases with rfl | rfl
        · simp [oddCount] at hpow
        · have hm1 : n % 2 = 1 := by omega
          simp [oddCount, hm1] at hpow
      refine ⟨2, hk2, ?_⟩
      have hT1 : T n = (3 * n + 1) / 2 := T_odd hev
      have hT1ev : ((3 * n + 1) / 2) % 2 = 0 := by omega
      have hT2 : T^[2] n = ((3 * n + 1) / 2) / 2 := by
        change T (T n) = _
        rw [hT1, T_even hT1ev]
      rw [hT2]
      omega
    · have hq_eq : n = 4 * (n / 4) + 3 := by omega
      by_contra hno
      push Not at hno
      set a := oddCount T n k
      have hfail : 2 ^ k * n ^ a ≤ (3 * n + 1) ^ a :=
        Collatz.P.S0007 n k (by omega) hno
      have ha_pos : 1 ≤ a := by
        by_contra ha0
        have haeq : a = 0 := by omega
        rw [haeq] at hfail hpow
        simp at hfail hpow
        have hk0 : k = 0 := by
          by_contra hne
          have : 2 ≤ 2 ^ k := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        subst hk0
        omega
      by_cases hk400 : 400 ≤ k
      · have hn_le : n ≤ 1500000000 := h41 n a k (by omega) hk hpow hfail
        obtain ⟨j, hj, hjlt⟩ := hdrop n hn hn_le
        have := hno j (le_trans hj hk400)
        omega
      · by_cases hk149 : 149 ≤ k
        · have hfg := farey_gap 84 53 317 200 k a h_f1 h_f2 (by norm_num) hpow (by omega)
          have hgap : 3 ^ a * 193 ≤ 2 ^ k * 192 := by
            have hmul : 2 ^ 317 * (3 ^ a * 193) ≤ 2 ^ 317 * (2 ^ k * 192) := by
              calc 2 ^ 317 * (3 ^ a * 193) = (2 ^ 317 * 3 ^ a) * 193 := by ring
                _ ≤ (2 ^ k * 3 ^ 200) * 193 := Nat.mul_le_mul_right 193 hfg
                _ = 2 ^ k * (3 ^ 200 * 193) := by ring
                _ ≤ 2 ^ k * (2 ^ 317 * 192) := Nat.mul_le_mul_left _ h_f3
                _ = 2 ^ 317 * (2 ^ k * 192) := by ring
            exact Nat.le_of_mul_le_mul_left hmul (by positivity)
          have ha_le : a ≤ 252 := by
            by_contra hgt
            have h3 : 3 ^ 253 ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : 2 ^ k ≤ 2 ^ 400 := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have h3n : 3 * n ≤ 193 * a := bound_n_of_gap ha_pos hgap hfail
          have hqle : n / 4 ≤ 4052 := by omega
          obtain ⟨j, hj, hjlt⟩ := drops_mod4_3_16212 (n / 4) hqle
          rw [← hq_eq] at hjlt
          have := hno j (by omega)
          omega
        · have hfg := farey_gap 84 53 65 41 k a h_f1 h_g2 (by norm_num) hpow (by omega)
          have hgap : 3 ^ a * 88 ≤ 2 ^ k * 87 := by
            have hmul : 2 ^ 65 * (3 ^ a * 88) ≤ 2 ^ 65 * (2 ^ k * 87) := by
              calc 2 ^ 65 * (3 ^ a * 88) = (2 ^ 65 * 3 ^ a) * 88 := by ring
                _ ≤ (2 ^ k * 3 ^ 41) * 88 := Nat.mul_le_mul_right 88 hfg
                _ = 2 ^ k * (3 ^ 41 * 88) := by ring
                _ ≤ 2 ^ k * (2 ^ 65 * 87) := Nat.mul_le_mul_left _ h_g3
                _ = 2 ^ 65 * (2 ^ k * 87) := by ring
            exact Nat.le_of_mul_le_mul_left hmul (by positivity)
          have ha_le : a ≤ 94 := by
            by_contra hgt
            have h3 : 3 ^ 95 ≤ 3 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : 2 ^ k ≤ 2 ^ 149 := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have h3n : 3 * n ≤ 88 * a := bound_n_of_gap ha_pos hgap hfail
          have hqle : n / 4 ≤ 688 := by omega
          have hpow' : 3 ^ oddCount T (4 * (n / 4) + 3) k < 2 ^ k := by
            rw [← hq_eq]; exact hpow
          obtain ⟨j, hj, hjlt⟩ := cst_mod4_3_2757 (n / 4) k hqle hpow'
          rw [← hq_eq] at hjlt
          have := hno j hj
          omega
