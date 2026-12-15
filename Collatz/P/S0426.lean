import Collatz.S.S0426

namespace Collatz.P.S0426Aux

open Collatz

private lemma step_add (n i j : ℕ) : T^[i + j] n = T^[j] (T^[i] n) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

private lemma oddCount_add (n i j : ℕ) :
    oddCount T n (i + j) = oddCount T n i + oddCount T (T^[i] n) j := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    rw [← Nat.add_assoc, oddCount, oddCount, ih, Nat.add_assoc, step_add n i j]

private lemma exists_prev_record (n j : ℕ) (hj : 0 < j) :
    ∃ r < j,
      (∀ i < r, 2 ^ i * 3 ^ oddCount T n r < 2 ^ r * 3 ^ oddCount T n i) ∧
      (∀ s, r < s → s < j → 2 ^ s * 3 ^ oddCount T n r ≤ 2 ^ r * 3 ^ oddCount T n s) := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exact ⟨0, by omega, fun i hi => by omega, fun s hs1 hs2 => by omega⟩
    · obtain ⟨r, hr_lt, hr_rec, hr_max⟩ := ih hk_pos
      by_cases hbeat : 2 ^ r * 3 ^ oddCount T n k < 2 ^ k * 3 ^ oddCount T n r
      · refine ⟨k, by omega, ?_, fun s hs1 hs2 => by omega⟩
        intro i hi
        rcases lt_trichotomy i r with hir | rfl | hri
        · have h1 := hr_rec i hir
          have hmul : (2 ^ i * 3 ^ oddCount T n r) * (2 ^ r * 3 ^ oddCount T n k) <
              (2 ^ r * 3 ^ oddCount T n i) * (2 ^ k * 3 ^ oddCount T n r) :=
            Nat.mul_lt_mul_of_lt_of_lt h1 hbeat
          have hrew : (2 ^ r * 3 ^ oddCount T n r) * (2 ^ i * 3 ^ oddCount T n k) <
              (2 ^ r * 3 ^ oddCount T n r) * (2 ^ k * 3 ^ oddCount T n i) := by
            linarith [show (2 ^ i * 3 ^ oddCount T n r) * (2 ^ r * 3 ^ oddCount T n k) =
              (2 ^ r * 3 ^ oddCount T n r) * (2 ^ i * 3 ^ oddCount T n k) by ring,
              show (2 ^ r * 3 ^ oddCount T n i) * (2 ^ k * 3 ^ oddCount T n r) =
              (2 ^ r * 3 ^ oddCount T n r) * (2 ^ k * 3 ^ oddCount T n i) by ring]
          exact Nat.lt_of_mul_lt_mul_left hrew
        · exact hbeat
        · have h1 := hr_max i hri hi
          have hmul : (2 ^ i * 3 ^ oddCount T n r) * (2 ^ r * 3 ^ oddCount T n k) <
              (2 ^ r * 3 ^ oddCount T n i) * (2 ^ k * 3 ^ oddCount T n r) :=
            Nat.mul_lt_mul_of_le_of_lt h1 hbeat (by positivity)
          have hrew : (2 ^ r * 3 ^ oddCount T n r) * (2 ^ i * 3 ^ oddCount T n k) <
              (2 ^ r * 3 ^ oddCount T n r) * (2 ^ k * 3 ^ oddCount T n i) := by
            linarith [show (2 ^ i * 3 ^ oddCount T n r) * (2 ^ r * 3 ^ oddCount T n k) =
              (2 ^ r * 3 ^ oddCount T n r) * (2 ^ i * 3 ^ oddCount T n k) by ring,
              show (2 ^ r * 3 ^ oddCount T n i) * (2 ^ k * 3 ^ oddCount T n r) =
              (2 ^ r * 3 ^ oddCount T n r) * (2 ^ k * 3 ^ oddCount T n i) by ring]
          exact Nat.lt_of_mul_lt_mul_left hrew
      · refine ⟨r, by omega, hr_rec, ?_⟩
        intro s hs1 hs2
        by_cases hsk : s = k
        · subst hsk; omega
        · exact hr_max s hs1 (by omega)

end Collatz.P.S0426Aux

open Collatz Collatz.P.S0426Aux in
theorem Collatz.P.S0426 : Collatz.S.S0426 := by
  intro h306 n j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hrec
    obtain ⟨r, hr_lt, hr_rec, hr_max⟩ := exists_prev_record n j hj
    set d := j - r
    have hd_pos : 0 < d := by omega
    have hrd : r + d = j := by omega
    have hcontract : 3 ^ oddCount T (T^[r] n) d < 2 ^ d := by
      have h1 := hrec r hr_lt
      rw [← hrd, pow_add, oddCount_add, pow_add] at h1
      have hrew : (2 ^ r * 3 ^ oddCount T n r) * 3 ^ oddCount T (T^[r] n) d <
          (2 ^ r * 3 ^ oddCount T n r) * 2 ^ d := by
        linarith [show 2 ^ r * (3 ^ oddCount T n r * 3 ^ oddCount T (T^[r] n) d) =
          (2 ^ r * 3 ^ oddCount T n r) * 3 ^ oddCount T (T^[r] n) d by ring,
          show 2 ^ r * 2 ^ d * 3 ^ oddCount T n r =
          (2 ^ r * 3 ^ oddCount T n r) * 2 ^ d by ring]
      exact Nat.lt_of_mul_lt_mul_left hrew
    have hfirst : ∀ t < d, 2 ^ t ≤ 3 ^ oddCount T (T^[r] n) t := by
      intro t ht
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · simp [oddCount]
      · have h1 := hr_max (r + t) (by omega) (by omega)
        rw [pow_add, oddCount_add, pow_add] at h1
        have hrew : (2 ^ r * 3 ^ oddCount T n r) * 2 ^ t ≤
            (2 ^ r * 3 ^ oddCount T n r) * 3 ^ oddCount T (T^[r] n) t := by
          linarith [show 2 ^ r * 2 ^ t * 3 ^ oddCount T n r =
            (2 ^ r * 3 ^ oddCount T n r) * 2 ^ t by ring,
            show 2 ^ r * (3 ^ oddCount T n r * 3 ^ oddCount T (T^[r] n) t) =
            (2 ^ r * 3 ^ oddCount T n r) * 3 ^ oddCount T (T^[r] n) t by ring]
        exact Nat.le_of_mul_le_mul_left hrew (by positivity)
    have hstep := (h306 (T^[r] n) d hcontract hfirst).2
    rw [← step_add, hrd] at hstep
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · simp only [Function.iterate_zero_apply] at hstep
      omega
    · have hih := ih r hr_lt hr_pos hr_rec
      omega
