import Collatz.Known.Tasks.T005

namespace Collatz.Loop

/-- On odd numbers the carry-less map is the Gray code `n ↦ n xor (n/2)`. -/
theorem CL_odd {n : ℕ} (h : n % 2 = 1) : CL n = n ^^^ n / 2 := by
  unfold CL
  rw [if_neg (by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  have h2 : (2 * n).testBit (i + 1) = n.testBit i := by
    rw [show 2 * n = n * 2 ^ 1 by ring, Nat.testBit_mul_two_pow]; simp
  have h1 : (1 : ℕ).testBit (i + 1) = false := by
    rw [← Nat.testBit_div_two]; simp
  rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor,
    Nat.testBit_div_two, h1, h2]
  cases n.testBit i <;> cases n.testBit (i + 1) <;> rfl

theorem CL_bit {n : ℕ} (h : n % 2 = 1) (i : ℕ) :
    (CL n).testBit i = (n.testBit i ^^ n.testBit (i + 1)) := by
  rw [CL_odd h, Nat.testBit_xor, Nat.testBit_div_two]

theorem odd_iff_bit0 (n : ℕ) : n % 2 = 1 ↔ n.testBit 0 = true := by simp

theorem CL_lt {n s : ℕ} (h : n % 2 = 1) (hn : n < 2 ^ s) : CL n < 2 ^ s := by
  rw [CL_odd h]
  exact Nat.xor_lt_two_pow hn (lt_of_le_of_lt (Nat.div_le_self _ _) hn)

theorem CL_ne_zero {n : ℕ} (h : n % 2 = 1) : CL n ≠ 0 := by
  rw [CL_odd h]
  intro h0
  have : n = n / 2 := by
    have e : (n ^^^ n / 2) ^^^ n / 2 = n := by
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rw [h0, Nat.zero_xor] at e
    exact e.symm
  omega

/-- An odd run of the carry-less map: if the lowest set bit of `n - 1` is bit `j + 1`,
then after `j + 1` steps the orbit is even, nonzero, and still below `2^s`. -/
theorem odd_run (s : ℕ) : ∀ j n : ℕ, n.testBit 0 = true →
    (∀ i, 1 ≤ i → i < j + 1 → n.testBit i = false) → n.testBit (j + 1) = true →
    n < 2 ^ s → ∃ k, CL^[k] n % 2 = 0 ∧ CL^[k] n ≠ 0 ∧ CL^[k] n < 2 ^ s := by
  intro j
  induction j with
  | zero =>
    intro n h0 _ h1 hs
    have ho : n % 2 = 1 := (odd_iff_bit0 n).mpr h0
    refine ⟨1, ?_, CL_ne_zero ho, CL_lt ho hs⟩
    have : (CL n).testBit 0 = false := by rw [CL_bit ho, h0, h1]; rfl
    simp only [Function.iterate_one]
    by_contra hc
    have : (CL n) % 2 = 1 := by omega
    rw [odd_iff_bit0] at this
    simp_all
  | succ j ih =>
    intro n h0 hmid htop hs
    have ho : n % 2 = 1 := (odd_iff_bit0 n).mpr h0
    obtain ⟨k, hk⟩ := ih (CL n) (by rw [CL_bit ho, h0, hmid 1 le_rfl (by omega)]; rfl)
      (by
        intro i hi1 hi2
        rw [CL_bit ho, hmid i hi1 (by omega), hmid (i + 1) (by omega) (by omega)]; rfl)
      (by rw [CL_bit ho, hmid (j + 1) (by omega) (by omega), htop]; rfl)
      (CL_lt ho hs)
    exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

theorem T005_proved : T005_statement := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · -- even step
      have hlt : CL n < n := by unfold CL; rw [if_pos he]; omega
      have hpos : 0 < CL n := by unfold CL; rw [if_pos he]; omega
      obtain ⟨k, hk⟩ := ih _ hlt hpos
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
    · rcases Nat.lt_or_ge n 2 with h1 | h2
      · exact ⟨0, by simp; omega⟩
      -- odd n ≥ 3: find the lowest set bit above bit 0
      have hex : ∃ i, n.testBit (i + 1) = true := by
        obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (show n / 2 ≠ 0 by omega)
        exact ⟨i, by rw [← Nat.testBit_div_two]; exact hi⟩
      classical
      let j := Nat.find hex
      have htop : n.testBit (j + 1) = true := Nat.find_spec hex
      have hmid : ∀ i, 1 ≤ i → i < j + 1 → n.testBit i = false := by
        intro i hi1 hi2
        have := Nat.find_min hex (show i - 1 < j by omega)
        rw [show i - 1 + 1 = i by omega] at this
        simpa using this
      set s := Nat.log 2 n
      have hs1 : 2 ^ s ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hs2 : n < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      obtain ⟨k, hev, hne, hlt⟩ :=
        odd_run (s + 1) j n ((odd_iff_bit0 n).mp ho) hmid htop hs2
      set m := CL^[k] n
      have hCm : CL m = m / 2 := by unfold CL; rw [if_pos hev]
      have hp : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
      obtain ⟨k', hk'⟩ := ih (m / 2) (by omega) (by omega)
      refine ⟨k' + 1 + k, ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_succ_apply, hCm]
      exact hk'

end Collatz.Loop
