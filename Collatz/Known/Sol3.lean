import Collatz.Known.Sol1
import Collatz.Known.Sol2

/-! Unit 3: no nontrivial `T`-cycle has at most 40 odd steps. -/

namespace Collatz

/-! ### (a) kernel-checked range: every positive `n ≤ 400` reaches 1 -/

/-- Fuel-bounded check that the `T`-orbit of `n` hits 1. -/
def reachB : ℕ → ℕ → Bool
  | 0, n => n == 1
  | f + 1, n => n == 1 || reachB f (T n)

theorem reachB_sound : ∀ f n, reachB f n = true → Reaches T n 1
  | 0, n, h => ⟨0, by simpa [reachB] using h⟩
  | f + 1, n, h => by
    simp only [reachB, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨k, hk⟩ := reachB_sound f (T n) h
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

/-- All of `1, …, N` pass `reachB` with fuel `f`. -/
def checkUpTo (f : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => checkUpTo f n && reachB f (n + 1)

theorem checkUpTo_sound (f : ℕ) : ∀ N, checkUpTo f N = true → VerifiedUpTo N
  | 0, _ => fun n hn hle => by omega
  | N + 1, h => by
    simp only [checkUpTo, Bool.and_eq_true] at h
    intro n hn hle
    rcases Nat.lt_or_ge n (N + 1) with hlt | hge
    · exact checkUpTo_sound f N h.1 n hn (by omega)
    · have hn' : n = N + 1 := by omega
      subst hn'
      exact reachB_sound f _ h.2

theorem verified400 : VerifiedUpTo 400 :=
  checkUpTo_sound 100 400 (by decide +kernel)

/-! ### (c) upper bound from the product formula -/

/-- If every orbit point exceeds `B`, each odd step multiplies by at most `(3B+4)/(2(B+1))`. -/
theorem mul_pow_oddCount_le (B x : ℕ) (hB : ∀ i, B < T^[i] x) : ∀ j : ℕ,
    (B + 1) ^ (oddCount T x j) * (2 ^ j * T^[j] x) ≤ (3 * B + 4) ^ (oddCount T x j) * x := by
  intro j
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hy := hB j
    rcases Nat.mod_two_eq_zero_or_one (T^[j] x) with h | h
    · rw [oddCount_succ_even h]
      calc (B + 1) ^ (oddCount T x j) * (2 ^ (j + 1) * T (T^[j] x))
          = (B + 1) ^ (oddCount T x j) * (2 ^ j * (2 * T (T^[j] x))) := by ring
        _ = (B + 1) ^ (oddCount T x j) * (2 ^ j * T^[j] x) := by rw [two_T_even h]
        _ ≤ _ := ih
    · rw [oddCount_succ_odd h]
      have key : (B + 1) * (3 * T^[j] x + 1) ≤ (3 * B + 4) * T^[j] x := by nlinarith
      calc (B + 1) ^ (oddCount T x j + 1) * (2 ^ (j + 1) * T (T^[j] x))
          = (B + 1) ^ (oddCount T x j) * 2 ^ j * ((B + 1) * (2 * T (T^[j] x))) := by ring
        _ = (B + 1) ^ (oddCount T x j) * 2 ^ j * ((B + 1) * (3 * T^[j] x + 1)) := by
            rw [two_T_odd h]
        _ ≤ (B + 1) ^ (oddCount T x j) * 2 ^ j * ((3 * B + 4) * T^[j] x) :=
            Nat.mul_le_mul_left _ key
        _ = (3 * B + 4) * ((B + 1) ^ (oddCount T x j) * (2 ^ j * T^[j] x)) := by ring
        _ ≤ (3 * B + 4) * ((3 * B + 4) ^ (oddCount T x j) * x) := Nat.mul_le_mul_left _ ih
        _ = (3 * B + 4) ^ (oddCount T x j + 1) * x := by ring

/-! ### (d) finite arithmetic -/

/-- For `K ≤ 40`, the least power of two above `3^K` already beats `(3 + 1/401)^K`. -/
theorem arith_check : ∀ K, K ≤ 40 →
    (3 * 400 + 4) ^ K < (400 + 1) ^ K * 2 ^ (Nat.log2 (3 ^ K) + 1) := by
  decide +kernel

theorem L1_40 : L1_statement 40 := by
  intro x p hx hp hcyc hK
  by_contra hne
  push_neg at hne
  have hB : ∀ i, 400 < T^[i] x := LIB_08 400 x p verified400 hx hp hcyc hne.1 hne.2
  have hlow := pow_oddCount_mul_le x p
  have hup := mul_pow_oddCount_le 400 x hB p
  rw [hcyc] at hlow hup
  generalize oddCount T x p = K at hK hlow hup
  have h1 : 3 ^ K ≤ 2 ^ p := Nat.le_of_mul_le_mul_right hlow hx
  have h2 : 3 ^ K ≠ 2 ^ p := by
    intro h
    have ho : Odd (3 ^ K) := Odd.pow (by decide)
    have he : Even (2 ^ p) := Nat.even_pow.mpr ⟨even_two, hp.ne'⟩
    rw [h] at ho
    exact (Nat.not_even_iff_odd.mpr ho) he
  have h3 : 3 ^ K < 2 ^ p := lt_of_le_of_ne h1 h2
  have h4 : Nat.log2 (3 ^ K) < p := (Nat.log2_lt (by positivity)).mpr h3
  have h5 : (400 + 1) ^ K * 2 ^ p ≤ (3 * 400 + 4) ^ K := by
    have h : (400 + 1) ^ K * 2 ^ p * x ≤ (3 * 400 + 4) ^ K * x := by
      rw [mul_assoc]; exact hup
    exact Nat.le_of_mul_le_mul_right h hx
  have h6 := arith_check K hK
  have h7 : 2 ^ (Nat.log2 (3 ^ K) + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) h4
  have h8 : (400 + 1) ^ K * 2 ^ (Nat.log2 (3 ^ K) + 1) ≤ (400 + 1) ^ K * 2 ^ p :=
    Nat.mul_le_mul_left _ h7
  exact absurd (lt_of_lt_of_le h6 (h8.trans h5)) (lt_irrefl _)

end Collatz
