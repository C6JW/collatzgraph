import Collatz.S.S0038

namespace Collatz.P.S0038Aux

open Collatz

theorem T_even {x : ℕ} (h : x % 2 = 0) : T x = x / 2 := by
  unfold T; rw [if_pos h]

theorem T_odd {x : ℕ} (h : x % 2 ≠ 0) : T x = (3 * x + 1) / 2 := by
  unfold T; rw [if_neg h]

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
    have hq0 : q = 0 := by omega
    subst hq0
    have h0 : cstB 3 fuel (T^[0] 3) (2 ^ 0) (3 ^ oddCount T 3 0) = true := by
      simpa [cst3Mod4, oddCount] using h
    exact cstB_sound 3 fuel 0 h0 k (Nat.zero_le k) hk
  | Q + 1, h, q, k, hq, hk => by
    simp only [cst3Mod4, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge q (Q + 1) with hlt | hge
    · exact cst3Mod4_sound fuel Q h.1 q k (by omega) hk
    · have hqeq : q = Q + 1 := by omega
      subst hqeq
      have h0 : cstB (4 * (Q + 1) + 3) fuel (T^[0] (4 * (Q + 1) + 3)) (2 ^ 0)
          (3 ^ oddCount T (4 * (Q + 1) + 3) 0) = true := by
        simpa [oddCount] using h.2
      exact cstB_sound (4 * (Q + 1) + 3) fuel 0 h0 k (Nat.zero_le k) hk

theorem cst_mod4_3_le_4614 :
    ∀ q k, q ≤ 1152 → 3 ^ oddCount T (4 * q + 3) k < 2 ^ k →
      ∃ i, i ≤ k ∧ T^[i] (4 * q + 3) < 4 * q + 3 :=
  cst3Mod4_sound 84 1152 (by decide +kernel)

end Collatz.P.S0038Aux

open Collatz in
theorem Collatz.P.S0038 : Collatz.S.S0038 := by
  intro h36 n k hn hk
  by_cases hbig : 4614 < n
  · refine ⟨k, le_rfl, ?_⟩
    by_contra hge
    have hle : n ≤ 4614 := h36 n k (by omega) hk (by omega)
    omega
  · by_cases hev : n % 2 = 0
    · have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this
        simp [oddCount] at hk
      refine ⟨1, hk1, ?_⟩
      simp only [Function.iterate_one]
      unfold T
      rw [if_pos hev]
      omega
    · by_cases hmod4 : n % 4 = 1
      · have hk2 : 2 ≤ k := by
          by_contra hklt
          have hcases : k = 0 ∨ k = 1 := by omega
          rcases hcases with rfl | rfl
          · simp [oddCount] at hk
          · have hm1 : n % 2 = 1 := by omega
            simp [oddCount, hm1] at hk
        refine ⟨2, hk2, ?_⟩
        have hT1 : T n = (3 * n + 1) / 2 := Collatz.P.S0038Aux.T_odd hev
        have hT1ev : ((3 * n + 1) / 2) % 2 = 0 := by omega
        have hT2 : T^[2] n = ((3 * n + 1) / 2) / 2 := by
          change T (T n) = _
          rw [hT1, Collatz.P.S0038Aux.T_even hT1ev]
        rw [hT2]
        omega
      · have hq : n = 4 * (n / 4) + 3 := by omega
        have hqle : n / 4 ≤ 1152 := by omega
        rw [hq] at hk ⊢
        exact Collatz.P.S0038Aux.cst_mod4_3_le_4614 (n / 4) k hqle hk
