import Collatz.S.S0259

namespace Collatz.P

open Collatz.D

private lemma two_mul_27_pow_five_le : 2 * 27 ^ 5 ≤ 32 ^ 5 := by norm_num

private lemma exists_N_lt (C : ℕ) : ∃ N : ℕ, 0 < N ∧ C * 27 ^ N < 32 ^ N := by
  refine ⟨5 * (C + 1), by omega, ?_⟩
  have h1 : C < 2 ^ (C + 1) := lt_trans (Nat.lt_succ_self C) Nat.lt_two_pow_self
  have h2 : (2 * 27 ^ 5) ^ (C + 1) ≤ (32 ^ 5) ^ (C + 1) :=
    Nat.pow_le_pow_left two_mul_27_pow_five_le (C + 1)
  have h3 : C * 27 ^ (5 * (C + 1)) < 2 ^ (C + 1) * 27 ^ (5 * (C + 1)) :=
    Nat.mul_lt_mul_of_pos_right h1 (by positivity)
  calc
    C * 27 ^ (5 * (C + 1)) < 2 ^ (C + 1) * 27 ^ (5 * (C + 1)) := h3
    _ = (2 * 27 ^ 5) ^ (C + 1) := by rw [mul_pow, ← pow_mul]
    _ ≤ (32 ^ 5) ^ (C + 1) := h2
    _ = 32 ^ (5 * (C + 1)) := by rw [← pow_mul]

private lemma oddCount_add {f : ℕ → ℕ} (x a b : ℕ) :
    oddCount f x (a + b) = oddCount f x a + oddCount f (f^[a] x) b := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [Nat.add_succ, oddCount, oddCount, ih, Nat.add_assoc]
    congr 2
    rw [Nat.add_comm a b, Function.iterate_add_apply]

private lemma T3d_even {d n : ℕ} (h : n % 2 = 0) : T3d d n = n / 2 := by
  simp [T3d, h]

private lemma T3d_odd {d n : ℕ} (h : n % 2 = 1) : T3d d n = (3 * n + d) / 2 := by
  simp [T3d, h]

private lemma rem_le_pow (N t : ℕ) (ht : t ≤ N) : 27 ^ t * 32 ^ (N - t) ≤ 32 ^ N := by
  have hpow : 27 ^ t ≤ 32 ^ t := Nat.pow_le_pow_left (by omega) t
  calc
    27 ^ t * 32 ^ (N - t) ≤ 32 ^ t * 32 ^ (N - t) := Nat.mul_le_mul_right _ hpow
    _ = 32 ^ (t + (N - t)) := (pow_add 32 t (N - t)).symm
    _ = 32 ^ N := by rw [Nat.add_sub_of_le ht]

private lemma rem_strict_anti {N t1 t2 : ℕ} (h12 : t1 < t2) (ht2 : t2 ≤ N) :
    27 ^ t2 * 32 ^ (N - t2) < 27 ^ t1 * 32 ^ (N - t1) := by
  have hsplit1 : N - t1 = (t2 - t1) + (N - t2) := by omega
  have hsplit2 : t2 = t1 + (t2 - t1) := by omega
  have hlt : 27 ^ (t2 - t1) < 32 ^ (t2 - t1) :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  have hpos1 : 0 < 27 ^ t1 := by positivity
  have hpos2 : 0 < 32 ^ (N - t2) := by positivity
  have h27 : 27 ^ t2 = 27 ^ t1 * 27 ^ (t2 - t1) := by
    rw [← pow_add, ← hsplit2]
  have h32 : 32 ^ (N - t1) = 32 ^ (t2 - t1) * 32 ^ (N - t2) := by
    rw [← pow_add, ← hsplit1]
  calc
    27 ^ t2 * 32 ^ (N - t2)
      = 27 ^ t1 * 27 ^ (t2 - t1) * 32 ^ (N - t2) := by rw [h27]
    _ < 27 ^ t1 * 32 ^ (t2 - t1) * 32 ^ (N - t2) := by
        exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hlt hpos1) hpos2
    _ = 27 ^ t1 * (32 ^ (t2 - t1) * 32 ^ (N - t2)) := by ring
    _ = 27 ^ t1 * 32 ^ (N - t1) := by rw [← h32]

private lemma block_steps (K R : ℕ) (hK_odd : K % 2 = 1) (hRK : 32 * R ≤ K) :
    let d := 5 * K
    let y := 19 * K - 32 * R
    (T3d d)^[0] y = 19 * K - 32 * R ∧
    (T3d d)^[1] y = 31 * K - 48 * R ∧
    (T3d d)^[2] y = 49 * K - 72 * R ∧
    (T3d d)^[3] y = 76 * K - 108 * R ∧
    (T3d d)^[4] y = 38 * K - 54 * R ∧
    (T3d d)^[5] y = 19 * K - 27 * R ∧
    oddCount (T3d d) y 5 = 3 := by
  intro d y
  have h0 : (T3d d)^[0] y = 19 * K - 32 * R := rfl
  have hp0 : (19 * K - 32 * R) % 2 = 1 := by omega
  have h1 : (T3d d)^[1] y = 31 * K - 48 * R := by
    simp only [Function.iterate_one, y, d]
    rw [T3d_odd hp0]
    omega
  have hp1 : (31 * K - 48 * R) % 2 = 1 := by omega
  have h2 : (T3d d)^[2] y = 49 * K - 72 * R := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, Function.iterate_succ_apply', h1]
    rw [T3d_odd hp1]
    dsimp only [d]
    omega
  have hp2 : (49 * K - 72 * R) % 2 = 1 := by omega
  have h3 : (T3d d)^[3] y = 76 * K - 108 * R := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, Function.iterate_succ_apply', h2]
    rw [T3d_odd hp2]
    dsimp only [d]
    omega
  have hp3 : (76 * K - 108 * R) % 2 = 0 := by omega
  have h4 : (T3d d)^[4] y = 38 * K - 54 * R := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, Function.iterate_succ_apply', h3]
    rw [T3d_even hp3]
    omega
  have hp4 : (38 * K - 54 * R) % 2 = 0 := by omega
  have h5 : (T3d d)^[5] y = 19 * K - 27 * R := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, Function.iterate_succ_apply', h4]
    rw [T3d_even hp4]
    omega
  have hodd : oddCount (T3d d) y 5 = 3 := by
    simp only [oddCount, h0, h1, h2, h3, h4, hp0, hp1, hp2, hp3, hp4]
  exact ⟨h0, h1, h2, h3, h4, h5, hodd⟩

private lemma orbit_block (N K : ℕ) (hK_odd : K % 2 = 1) (hK_ge : 32 ^ N ≤ K) :
    let d := 5 * K
    let x := 19 * K - 32 ^ N
    ∀ t : ℕ, t ≤ N →
      (T3d d)^[5 * t] x = 19 * K - 27 ^ t * 32 ^ (N - t) ∧
      oddCount (T3d d) x (5 * t) = 3 * t := by
  intro d x t ht
  induction t with
  | zero =>
    simp [oddCount, x]
  | succ t ih =>
    obtain ⟨hval, hodd⟩ := ih (by omega)
    set R := 27 ^ t * 32 ^ (N - 1 - t)
    have h32R : 32 * R = 27 ^ t * 32 ^ (N - t) := by
      have hexp : N - t = (N - 1 - t) + 1 := by omega
      rw [hexp, pow_succ]
      dsimp only [R]
      ring
    have h27R : 27 * R = 27 ^ (t + 1) * 32 ^ (N - (t + 1)) := by
      have hexp : N - (t + 1) = N - 1 - t := by omega
      rw [hexp, pow_succ]
      dsimp only [R]
      ring
    have hRK : 32 * R ≤ K := by
      rw [h32R]
      exact le_trans (rem_le_pow N t (by omega)) hK_ge
    have hblk := block_steps K R hK_odd hRK
    have hval_next : (T3d d)^[5 * (t + 1)] x = 19 * K - 27 ^ (t + 1) * 32 ^ (N - (t + 1)) := by
      rw [show 5 * (t + 1) = 5 + 5 * t by omega, Function.iterate_add_apply, hval, ← h32R]
      rw [hblk.2.2.2.2.2.1, h27R]
    have hodd_next : oddCount (T3d d) x (5 * (t + 1)) = 3 * (t + 1) := by
      rw [show 5 * (t + 1) = 5 * t + 5 by omega, oddCount_add, hodd, hval, ← h32R,
        hblk.2.2.2.2.2.2]
      omega
    exact ⟨hval_next, hodd_next⟩

theorem S0259 : Collatz.S.S0259 := by
  intro C
  obtain ⟨N, hN_pos, hN_lt⟩ := exists_N_lt C
  set K := 6 * 32 ^ N + 1
  set d := 5 * K
  set x := 19 * K - 32 ^ N
  have hK_odd : K % 2 = 1 := by omega
  have hK_ge : 32 ^ N ≤ K := by omega
  have hd_odd : d % 2 = 1 := by omega
  have hd_mod3 : d % 3 ≠ 0 := by omega
  have hx_ge : 2 * d ≤ x := by omega
  have horb := orbit_block N K hK_odd hK_ge
  have hodd_total : oddCount (T3d d) x (5 * N) = 3 * N := (horb N le_rfl).2
  have hC_ineq : C * 3 ^ (oddCount (T3d d) x (5 * N)) < 2 ^ (5 * N) := by
    rw [hodd_total]
    have h3 : 3 ^ (3 * N) = 27 ^ N := by rw [pow_mul]; norm_num
    have h2 : 2 ^ (5 * N) = 32 ^ N := by rw [pow_mul]; norm_num
    rw [h3, h2]
    exact hN_lt
  have hstep_val : ∀ t r : ℕ, t < N → r < 5 →
      let R := 27 ^ t * 32 ^ (N - 1 - t)
      (r = 0 → (T3d d)^[5 * t + r] x = 19 * K - 32 * R) ∧
      (r = 1 → (T3d d)^[5 * t + r] x = 31 * K - 48 * R) ∧
      (r = 2 → (T3d d)^[5 * t + r] x = 49 * K - 72 * R) ∧
      (r = 3 → (T3d d)^[5 * t + r] x = 76 * K - 108 * R) ∧
      (r = 4 → (T3d d)^[5 * t + r] x = 38 * K - 54 * R) := by
    intro t r ht hr
    dsimp only
    set R := 27 ^ t * 32 ^ (N - 1 - t)
    have h32R : 32 * R = 27 ^ t * 32 ^ (N - t) := by
      have hexp : N - t = (N - 1 - t) + 1 := by omega
      rw [hexp, pow_succ]; dsimp only [R]; ring
    have hRK : 32 * R ≤ K := by
      rw [h32R]; exact le_trans (rem_le_pow N t (by omega)) hK_ge
    have hblk := block_steps K R hK_odd hRK
    have hbase : (T3d d)^[5 * t] x = 19 * K - 32 * R := by
      rw [h32R]; exact (horb t (by omega)).1
    have happ : (T3d d)^[5 * t + r] x = (T3d d)^[r] (19 * K - 32 * R) := by
      rw [Nat.add_comm, Function.iterate_add_apply, hbase]
    rw [happ]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; rw [h]; exact hblk.1
    · intro h; rw [h]; exact hblk.2.1
    · intro h; rw [h]; exact hblk.2.2.1
    · intro h; rw [h]; exact hblk.2.2.2.1
    · intro h; rw [h]; exact hblk.2.2.2.2.1
  -- Interval bounds by residue class j % 5
  have hrange : ∀ j : ℕ, j ≤ 5 * N →
      (j % 5 = 0 → 19 * K - 32 ^ N ≤ (T3d d)^[j] x ∧ (T3d d)^[j] x ≤ 19 * K) ∧
      (j % 5 = 1 → 30 * K < (T3d d)^[j] x ∧ (T3d d)^[j] x ≤ 31 * K) ∧
      (j % 5 = 2 → 48 * K < (T3d d)^[j] x ∧ (T3d d)^[j] x ≤ 49 * K) ∧
      (j % 5 = 3 → 75 * K < (T3d d)^[j] x ∧ (T3d d)^[j] x ≤ 76 * K) ∧
      (j % 5 = 4 → 37 * K < (T3d d)^[j] x ∧ (T3d d)^[j] x ≤ 38 * K) := by
    intro j hj
    by_cases hj_end : j = 5 * N
    · subst hj_end
      have hval : (T3d d)^[5 * N] x = 19 * K - 27 ^ N := by
        have := (horb N le_rfl).1
        simpa using this
      have h27 : 27 ^ N ≤ 32 ^ N := Nat.pow_le_pow_left (by omega) N
      have hmod : (5 * N) % 5 = 0 := by omega
      refine ⟨fun _ => ?_, fun h => by omega, fun h => by omega, fun h => by omega,
        fun h => by omega⟩
      rw [hval]
      exact ⟨Nat.sub_le_sub_left h27 (19 * K), Nat.sub_le _ _⟩
    · set t := j / 5
      set r := j % 5
      have ht : t < N := by omega
      have hr : r < 5 := by omega
      have hj_eq : j = 5 * t + r := by omega
      set R := 27 ^ t * 32 ^ (N - 1 - t)
      have h32R_le : 32 * R ≤ 32 ^ N := by
        have h32R : 32 * R = 27 ^ t * 32 ^ (N - t) := by
          have hexp : N - t = (N - 1 - t) + 1 := by omega
          rw [hexp, pow_succ]; dsimp only [R]; ring
        rw [h32R]
        exact rem_le_pow N t (by omega)
      have hsv := hstep_val t r ht hr
      rw [hj_eq]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rw [hsv.1 h]; omega
      · rw [hsv.2.1 h]; omega
      · rw [hsv.2.2.1 h]; omega
      · rw [hsv.2.2.2.1 h]; omega
      · rw [hsv.2.2.2.2 h]; omega
  refine ⟨d, x, 5 * N, hd_odd, hd_mod3, hx_ge, hC_ineq, ?_, ?_⟩
  · -- Non-dipping: x ≤ (T3d d)^[j] x for all j ≤ 5 * N
    intro j hj
    have hrg := hrange j hj
    have hmod : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
    have hx_le : x ≤ 19 * K := Nat.sub_le _ _
    rcases hmod with h0 | h1 | h2 | h3 | h4
    · exact (hrg.1 h0).1
    · have := (hrg.2.1 h1).1; omega
    · have := (hrg.2.2.1 h2).1; omega
    · have := (hrg.2.2.2.1 h3).1; omega
    · have := (hrg.2.2.2.2 h4).1; omega
  · -- Pairwise distinctness for all i < j ≤ 5 * N
    intro i j hij hj
    by_cases hmod_eq : i % 5 = j % 5
    · set t1 := i / 5
      set t2 := j / 5
      set r := i % 5
      have ht12 : t1 < t2 := by omega
      have ht2 : t2 ≤ N := by omega
      have hi_eq : i = 5 * t1 + r := by omega
      have hj_eq : j = 5 * t2 + r := by omega
      by_cases hr0 : r = 0
      · have hvi : (T3d d)^[i] x = 19 * K - 27 ^ t1 * 32 ^ (N - t1) := by
          rw [hi_eq, hr0, Nat.add_zero]; exact (horb t1 (by omega)).1
        have hvj : (T3d d)^[j] x = 19 * K - 27 ^ t2 * 32 ^ (N - t2) := by
          rw [hj_eq, hr0, Nat.add_zero]; exact (horb t2 ht2).1
        have hlt := rem_strict_anti ht12 ht2
        have hle1 : 27 ^ t1 * 32 ^ (N - t1) ≤ 32 ^ N := rem_le_pow N t1 (by omega)
        rw [hvi, hvj]
        omega
      · have ht2_lt : t2 < N := by omega
        have ht1_lt : t1 < N := by omega
        have hr_lt : r < 5 := by omega
        have hsv1 := hstep_val t1 r ht1_lt hr_lt
        have hsv2 := hstep_val t2 r ht2_lt hr_lt
        set R1 := 27 ^ t1 * 32 ^ (N - 1 - t1)
        set R2 := 27 ^ t2 * 32 ^ (N - 1 - t2)
        have hR_lt : R2 < R1 := rem_strict_anti (N := N - 1) ht12 (by omega)
        have h32R1 : 32 * R1 ≤ 32 ^ N := by
          have heq : 32 * R1 = 27 ^ t1 * 32 ^ (N - t1) := by
            have hexp : N - t1 = (N - 1 - t1) + 1 := by omega
            rw [hexp, pow_succ]; dsimp only [R1]; ring
          rw [heq]; exact rem_le_pow N t1 (by omega)
        rw [hi_eq, hj_eq]
        have hrc : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
        rcases hrc with h1 | h2 | h3 | h4
        · rw [hsv1.2.1 h1, hsv2.2.1 h1]; omega
        · rw [hsv1.2.2.1 h2, hsv2.2.2.1 h2]; omega
        · rw [hsv1.2.2.2.1 h3, hsv2.2.2.2.1 h3]; omega
        · rw [hsv1.2.2.2.2 h4, hsv2.2.2.2.2 h4]; omega
    · -- Different residue classes lie in pairwise disjoint intervals
      have hrgi := hrange i (by omega)
      have hrgj := hrange j hj
      have hmi : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
      have hmj : j % 5 = 0 ∨ j % 5 = 1 ∨ j % 5 = 2 ∨ j % 5 = 3 ∨ j % 5 = 4 := by omega
      rcases hmi with hi0 | hi1 | hi2 | hi3 | hi4 <;>
        rcases hmj with hj0 | hj1 | hj2 | hj3 | hj4
      · exact absurd (hi0.trans hj0.symm) hmod_eq
      · have := (hrgi.1 hi0).2; have := (hrgj.2.1 hj1).1; omega
      · have := (hrgi.1 hi0).2; have := (hrgj.2.2.1 hj2).1; omega
      · have := (hrgi.1 hi0).2; have := (hrgj.2.2.2.1 hj3).1; omega
      · have := (hrgi.1 hi0).2; have := (hrgj.2.2.2.2 hj4).1; omega
      · have := (hrgi.2.1 hi1).1; have := (hrgj.1 hj0).2; omega
      · exact absurd (hi1.trans hj1.symm) hmod_eq
      · have := (hrgi.2.1 hi1).2; have := (hrgj.2.2.1 hj2).1; omega
      · have := (hrgi.2.1 hi1).2; have := (hrgj.2.2.2.1 hj3).1; omega
      · have := (hrgi.2.1 hi1).2; have := (hrgj.2.2.2.2 hj4).1; omega
      · have := (hrgi.2.2.1 hi2).1; have := (hrgj.1 hj0).2; omega
      · have := (hrgi.2.2.1 hi2).1; have := (hrgj.2.1 hj1).2; omega
      · exact absurd (hi2.trans hj2.symm) hmod_eq
      · have := (hrgi.2.2.1 hi2).2; have := (hrgj.2.2.2.1 hj3).1; omega
      · have := (hrgi.2.2.1 hi2).1; have := (hrgj.2.2.2.2 hj4).2; omega
      · have := (hrgi.2.2.2.1 hi3).1; have := (hrgj.1 hj0).2; omega
      · have := (hrgi.2.2.2.1 hi3).1; have := (hrgj.2.1 hj1).2; omega
      · have := (hrgi.2.2.2.1 hi3).1; have := (hrgj.2.2.1 hj2).2; omega
      · exact absurd (hi3.trans hj3.symm) hmod_eq
      · have := (hrgi.2.2.2.1 hi3).1; have := (hrgj.2.2.2.2 hj4).2; omega
      · have := (hrgi.2.2.2.2 hi4).1; have := (hrgj.1 hj0).2; omega
      · have := (hrgi.2.2.2.2 hi4).1; have := (hrgj.2.1 hj1).2; omega
      · have := (hrgi.2.2.2.2 hi4).2; have := (hrgj.2.2.1 hj2).1; omega
      · have := (hrgi.2.2.2.2 hi4).2; have := (hrgj.2.2.2.1 hj3).1; omega
      · exact absurd (hi4.trans hj4.symm) hmod_eq

end Collatz.P
