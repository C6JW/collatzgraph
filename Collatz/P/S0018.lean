import Collatz.S.S0018

namespace Collatz.P.S0018Aux

open Collatz.D.CarryLessFamily

/-! ### Part 1: Elementary bitwise XOR and `testBit` lemmas on `ℕ` -/

theorem testBit_zero_val : ∀ i : ℕ, (0 : ℕ).testBit i = false
  | 0 => by rw [Nat.testBit_zero]; decide
  | i + 1 => by
    rw [← Nat.testBit_div_two]
    exact testBit_zero_val i

theorem testBit_two_mul_zero (n : ℕ) : (2 * n).testBit 0 = false := by
  rw [Nat.testBit_zero]
  have h : (2 * n) % 2 = 0 := by omega
  simp [h]

theorem testBit_two_mul_succ (n i : ℕ) : (2 * n).testBit (i + 1) = n.testBit i := by
  rw [← Nat.testBit_div_two]
  have h : 2 * n / 2 = n := by omega
  rw [h]

theorem xor_comm (a b : ℕ) : a ^^^ b = b ^^^ a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem xor_assoc (a b c : ℕ) : (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> decide

theorem xor_self (a : ℕ) : a ^^^ a = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_zero_val]
  cases a.testBit i <;> decide

theorem xor_zero (a : ℕ) : a ^^^ 0 = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_zero_val]
  cases a.testBit i <;> decide

theorem zero_xor (a : ℕ) : 0 ^^^ a = a := by
  rw [xor_comm, xor_zero]

theorem xor_four (a b c d : ℕ) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [xor_assoc, ← xor_assoc b c d, xor_comm b c, xor_assoc c b d, ← xor_assoc a c (b ^^^ d)]

theorem xor_right_comm (a b c : ℕ) : (a ^^^ b) ^^^ c = (a ^^^ c) ^^^ b := by
  rw [xor_assoc, xor_comm b c, ← xor_assoc]

theorem xor_cancel_left {a b c : ℕ} (h : a ^^^ b = a ^^^ c) : b = c := by
  have h1 := congrArg (a ^^^ ·) h
  rw [← xor_assoc, ← xor_assoc, xor_self, zero_xor, zero_xor] at h1
  exact h1

theorem xor_eq_zero_iff {a b : ℕ} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply xor_cancel_left (a := a)
    rw [xor_self, h]
  · rintro rfl
    exact xor_self a

theorem two_mul_xor (a b : ℕ) : 2 * (a ^^^ b) = (2 * a) ^^^ (2 * b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_xor, testBit_two_mul_zero, testBit_two_mul_zero, testBit_two_mul_zero]
    decide
  | succ i =>
    rw [Nat.testBit_xor, testBit_two_mul_succ, testBit_two_mul_succ, testBit_two_mul_succ,
      Nat.testBit_xor]

theorem four_mul_xor (a b : ℕ) : 4 * (a ^^^ b) = (4 * a) ^^^ (4 * b) := by
  rw [show 4 * (a ^^^ b) = 2 * (2 * (a ^^^ b)) by ring, two_mul_xor, two_mul_xor]
  congr 1 <;> ring

theorem sixteen_mul_xor (a b : ℕ) : 16 * (a ^^^ b) = (16 * a) ^^^ (16 * b) := by
  rw [show 16 * (a ^^^ b) = 4 * (4 * (a ^^^ b)) by ring, four_mul_xor, four_mul_xor]
  congr 1 <;> ring

theorem div_two_xor (a b : ℕ) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_div_two,
    Nat.testBit_div_two]

theorem mod_two_xor (a b : ℕ) : (a ^^^ b) % 2 = if a % 2 = b % 2 then 0 else 1 := by
  have h0 := Nat.testBit_xor a b 0
  rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at h0
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  rcases Nat.mod_two_eq_zero_or_one (a ^^^ b) with hab | hab <;>
  simp only [ha, hb, hab] at h0 ⊢ <;>
  first | decide | exact absurd h0 (by decide)

theorem one_xor_two_mul (k : ℕ) : 1 ^^^ (2 * k) = 1 + 2 * k := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_xor, testBit_two_mul_zero, Nat.testBit_zero, Nat.testBit_zero,
      show (1 + 2 * k) % 2 = 1 by omega]
    decide
  | succ i =>
    rw [Nat.testBit_xor, testBit_two_mul_succ]
    have h1 : (1 : ℕ).testBit (i + 1) = false := by
      rw [← Nat.testBit_div_two]
      exact testBit_zero_val i
    have h2 : (1 + 2 * k).testBit (i + 1) = k.testBit i := by
      rw [← Nat.testBit_div_two, show (1 + 2 * k) / 2 = k by omega]
    rw [h1, h2]
    cases k.testBit i <;> decide

theorem xor_eq_add_of_lt_two {r : ℕ} (hr : r < 2) (k : ℕ) : r ^^^ (2 * k) = r + 2 * k := by
  have h : r = 0 ∨ r = 1 := by omega
  rcases h with rfl | rfl
  · rw [zero_xor, zero_add]
  · exact one_xor_two_mul k

theorem xor_eq_add_of_lt_four {r : ℕ} (hr : r < 4) (k : ℕ) : r ^^^ (4 * k) = r + 4 * k := by
  have h2 : 2 ^^^ (4 * k) = 2 + 4 * k := by
    calc 2 ^^^ (4 * k)
        = (2 * 1) ^^^ (2 * (2 * k)) := by congr 1 <;> ring
      _ = 2 * (1 ^^^ (2 * k)) := (two_mul_xor 1 (2 * k)).symm
      _ = 2 * (1 + 2 * k) := by rw [one_xor_two_mul]
      _ = 2 + 4 * k := by ring
  have h : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · rw [zero_xor, zero_add]
  · rw [show 4 * k = 2 * (2 * k) by ring, one_xor_two_mul]
  · exact h2
  · calc 3 ^^^ (4 * k)
        = (1 ^^^ 2) ^^^ (4 * k) := by rw [show (3 : ℕ) = 1 ^^^ 2 by decide]
      _ = 1 ^^^ (2 ^^^ (4 * k)) := xor_assoc 1 2 (4 * k)
      _ = 1 ^^^ (2 + 4 * k) := by rw [h2]
      _ = 1 ^^^ (2 * (1 + 2 * k)) := by congr 1; ring
      _ = 1 + 2 * (1 + 2 * k) := one_xor_two_mul (1 + 2 * k)
      _ = 3 + 4 * k := by ring

/-! ### Part 2: Carry-less multiplication `clMul` -/

def clMul (c u : ℕ) : ℕ :=
  if c = 0 then 0
  else (if c % 2 = 1 then u else 0) ^^^ clMul (c / 2) (2 * u)
termination_by c
decreasing_by omega

theorem clMul_zero_left (u : ℕ) : clMul 0 u = 0 := by
  unfold clMul; simp

theorem clMul_eq (c u : ℕ) :
    clMul c u = (if c % 2 = 1 then u else 0) ^^^ clMul (c / 2) (2 * u) := by
  by_cases hc : c = 0
  · subst hc
    rw [show 0 / 2 = 0 by rfl, clMul_zero_left, clMul_zero_left, if_neg (by decide), zero_xor]
  · conv_lhs => unfold clMul
    rw [if_neg hc]

theorem clMul_zero_right (c : ℕ) : clMul c 0 = 0 := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    by_cases hc : c = 0
    · subst hc; exact clMul_zero_left 0
    · rw [clMul_eq c 0, Nat.mul_zero, ih (c / 2) (by omega), xor_zero]
      by_cases hmod : c % 2 = 1
      · rw [if_pos hmod]
      · rw [if_neg hmod]

theorem clMul_two_mul_right (c u : ℕ) : clMul c (2 * u) = 2 * clMul c u := by
  revert u
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro u
    by_cases hc : c = 0
    · subst hc; simp [clMul_zero_left]
    · rw [clMul_eq c (2 * u), clMul_eq c u, ih (c / 2) (by omega) (2 * u), two_mul_xor]
      by_cases hmod : c % 2 = 1
      · rw [if_pos hmod, if_pos hmod]
      · rw [if_neg hmod, if_neg hmod, Nat.mul_zero]

theorem clMul_two_mul_left (c u : ℕ) : clMul (2 * c) u = 2 * clMul c u := by
  rw [clMul_eq (2 * c) u, show (2 * c) % 2 = 0 by omega, show 2 * c / 2 = c by omega,
    if_neg (by decide), zero_xor, clMul_two_mul_right]

theorem clMul_four_mul_left (c u : ℕ) : clMul (4 * c) u = 4 * clMul c u := by
  rw [show 4 * c = 2 * (2 * c) by ring, clMul_two_mul_left, clMul_two_mul_left]
  ring

theorem clMul_16_mul_right (c u : ℕ) : clMul c (16 * u) = clMul (16 * c) u := by
  have h1 : 16 * u = 2 * (2 * (2 * (2 * u))) := by ring
  have h2 : 16 * c = 2 * (2 * (2 * (2 * c))) := by ring
  rw [h1, h2, clMul_two_mul_right, clMul_two_mul_right, clMul_two_mul_right, clMul_two_mul_right,
    clMul_two_mul_left, clMul_two_mul_left, clMul_two_mul_left, clMul_two_mul_left]

theorem clMul_256_mul_right (c u : ℕ) : clMul c (256 * u) = clMul (256 * c) u := by
  have h1 : 256 * u = 16 * (16 * u) := by ring
  have h2 : 256 * c = 16 * (16 * c) := by ring
  rw [h1, h2, clMul_16_mul_right, clMul_16_mul_right]

theorem clMul_one_right (c : ℕ) : clMul c 1 = c := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    by_cases hc : c = 0
    · subst hc; exact clMul_zero_left 1
    · rw [clMul_eq c 1, clMul_two_mul_right, ih (c / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one c with h | h
      · rw [if_neg (by omega), zero_xor]; omega
      · rw [if_pos h, one_xor_two_mul]; omega

theorem clMul_xor_left (a b u : ℕ) : clMul (a ^^^ b) u = clMul a u ^^^ clMul b u := by
  have main : ∀ s a b u, a + b = s → clMul (a ^^^ b) u = clMul a u ^^^ clMul b u := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro a b u hs
      by_cases h0 : a = 0 ∧ b = 0
      · rcases h0 with ⟨rfl, rfl⟩
        rw [zero_xor, clMul_zero_left, zero_xor]
      · have hlt : a / 2 + b / 2 < s := by omega
        rw [clMul_eq (a ^^^ b) u, clMul_eq a u, clMul_eq b u, div_two_xor,
          ih (a / 2 + b / 2) hlt (a / 2) (b / 2) (2 * u) rfl]
        have hlow : (if (a ^^^ b) % 2 = 1 then u else 0) =
            (if a % 2 = 1 then u else 0) ^^^ (if b % 2 = 1 then u else 0) := by
          rw [mod_two_xor]
          rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
          simp [ha, hb, zero_xor, xor_zero, xor_self]
        rw [hlow, xor_four]
  exact main (a + b) a b u rfl

theorem clMul_xor_right (c u v : ℕ) : clMul c (u ^^^ v) = clMul c u ^^^ clMul c v := by
  revert u v
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro u v
    by_cases hc : c = 0
    · subst hc; rw [clMul_zero_left, clMul_zero_left, clMul_zero_left, zero_xor]
    · rw [clMul_eq c (u ^^^ v), clMul_eq c u, clMul_eq c v, two_mul_xor,
        ih (c / 2) (by omega) (2 * u) (2 * v)]
      by_cases hmod : c % 2 = 1
      · rw [if_pos hmod, if_pos hmod, if_pos hmod, xor_four]
      · rw [if_neg hmod, if_neg hmod, if_neg hmod, zero_xor, zero_xor, zero_xor]

theorem clMul_even_mod_two (c u : ℕ) (hc : c % 2 = 0) : clMul c u % 2 = 0 := by
  have hc2 : c = 2 * (c / 2) := by omega
  rw [hc2, clMul_two_mul_left]
  omega

theorem clMul_even_div_two (c u : ℕ) (hc : c % 2 = 0) : clMul c u / 2 = clMul (c / 2) u := by
  have hc2 : c = 2 * (c / 2) := by omega
  conv_lhs => rw [hc2, clMul_two_mul_left]
  omega

theorem clMul_seven (u : ℕ) : clMul 7 u = u ^^^ (2 * u) ^^^ (4 * u) := by
  rw [clMul_eq 7 u, if_pos (by decide), show 7 / 2 = 3 by rfl,
    clMul_eq 3 (2 * u), if_pos (by decide), show 3 / 2 = 1 by rfl,
    clMul_eq 1 (2 * (2 * u)), if_pos (by decide), show 1 / 2 = 0 by rfl,
    clMul_zero_left, xor_zero, show 2 * (2 * u) = 4 * u by ring, ← xor_assoc]

theorem clMul_odd_eq_zero {c : ℕ} (hc : c % 2 = 1) : ∀ u, clMul c u = 0 → u = 0 := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro h
    by_cases hu : u = 0
    · exact hu
    · have h_unfold : clMul c u = u ^^^ (2 * clMul (c / 2) u) := by
        rw [clMul_eq c u, if_pos hc, clMul_two_mul_right]
      have h' : u ^^^ (2 * clMul (c / 2) u) = 0 := by rw [← h_unfold]; exact h
      have hmod : u % 2 = 0 := by
        have hm := congrArg (· % 2) h'
        rw [mod_two_xor, show (2 * clMul (c / 2) u) % 2 = 0 by omega] at hm
        rcases Nat.mod_two_eq_zero_or_one u with hu2 | hu2
        · exact hu2
        · rw [hu2] at hm; exact absurd hm (by decide)
      have hu2 : u = 2 * (u / 2) := by omega
      have h0 : clMul c (u / 2) = 0 := by
        rw [hu2, clMul_two_mul_right] at h
        omega
      have hdiv0 := ih (u / 2) (by omega) h0
      omega

theorem clMul_injective_of_odd {c u v : ℕ} (hc : c % 2 = 1) (h : clMul c u = clMul c v) :
    u = v := by
  have h0 : clMul c (u ^^^ v) = 0 := by
    rw [clMul_xor_right, h, xor_self]
  exact xor_eq_zero_iff.mp (clMul_odd_eq_zero hc (u ^^^ v) h0)

/-! ### Part 3: Residue modulo `x^2 + x + 1` (`modP : ℕ → Bool × Bool`) -/

def bxor : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

def mulW (p : Bool × Bool) : Bool × Bool := (p.2, bxor p.1 p.2)
def xor2 (p q : Bool × Bool) : Bool × Bool := (bxor p.1 q.1, bxor p.2 q.2)

theorem bxor_comm (a b : Bool) : bxor a b = bxor b a := by
  cases a <;> cases b <;> rfl

theorem bxor_assoc (a b c : Bool) : bxor (bxor a b) c = bxor a (bxor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bxor_four (a b c d : Bool) :
    bxor (bxor a b) (bxor c d) = bxor (bxor a c) (bxor b d) := by
  rw [bxor_assoc, ← bxor_assoc b c d, bxor_comm b c, bxor_assoc c b d, ← bxor_assoc a c (bxor b d)]

theorem xor2_four (p q r s : Bool × Bool) :
    xor2 (xor2 p q) (xor2 r s) = xor2 (xor2 p r) (xor2 q s) := by
  rcases p with ⟨a1, a2⟩; rcases q with ⟨b1, b2⟩
  rcases r with ⟨c1, c2⟩; rcases s with ⟨d1, d2⟩
  exact Prod.ext (bxor_four a1 b1 c1 d1) (bxor_four a2 b2 c2 d2)

theorem mulW_xor2 (p q : Bool × Bool) : mulW (xor2 p q) = xor2 (mulW p) (mulW q) := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def modP (n : ℕ) : Bool × Bool :=
  if n = 0 then (false, false)
  else xor2 (if n % 2 = 1 then (true, false) else (false, false)) (mulW (modP (n / 2)))
termination_by n
decreasing_by omega

theorem modP_zero : modP 0 = (false, false) := by
  unfold modP; simp

theorem modP_eq (n : ℕ) :
    modP n =
      xor2 (if n % 2 = 1 then (true, false) else (false, false)) (mulW (modP (n / 2))) := by
  by_cases hn : n = 0
  · subst hn
    rw [show 0 / 2 = 0 by rfl, modP_zero]
    decide
  · conv_lhs => unfold modP
    rw [if_neg hn]

theorem modP_two_mul (n : ℕ) : modP (2 * n) = mulW (modP n) := by
  rw [modP_eq (2 * n), show (2 * n) % 2 = 0 by omega, show 2 * n / 2 = n by omega,
    if_neg (by decide)]
  generalize mulW (modP n) = p
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem modP_xor (a b : ℕ) : modP (a ^^^ b) = xor2 (modP a) (modP b) := by
  have main : ∀ s a b, a + b = s → modP (a ^^^ b) = xor2 (modP a) (modP b) := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro a b hs
      by_cases h0 : a = 0 ∧ b = 0
      · rcases h0 with ⟨rfl, rfl⟩
        rw [zero_xor, modP_zero]
        rfl
      · have hlt : a / 2 + b / 2 < s := by omega
        rw [modP_eq (a ^^^ b), modP_eq a, modP_eq b, div_two_xor,
          ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl, mulW_xor2]
        have hlow :
            (if (a ^^^ b) % 2 = 1 then (true, false) else (false, false)) =
            xor2 (if a % 2 = 1 then (true, false) else (false, false))
              (if b % 2 = 1 then (true, false) else (false, false)) := by
          rw [mod_two_xor]
          rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
          simp only [ha, hb] <;> decide
        rw [hlow, xor2_four]
  exact main (a + b) a b rfl

theorem modP_clMul_seven (u : ℕ) : modP (clMul 7 u) = (false, false) := by
  rw [clMul_seven, modP_xor, modP_xor, modP_two_mul, show 4 * u = 2 * (2 * u) by ring,
    modP_two_mul, modP_two_mul]
  generalize modP u = p
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem modP_clMul_of_zero {c : ℕ} (hc : modP c = (false, false)) :
    ∀ u, modP (clMul c u) = (false, false) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    by_cases hu : u = 0
    · subst hu; rw [clMul_zero_right, modP_zero]
    · have hdecomp : u = (u % 2) ^^^ (2 * (u / 2)) := by
        rw [xor_eq_add_of_lt_two (by omega)]; omega
      conv_lhs => rw [hdecomp]
      rw [clMul_xor_right, modP_xor, clMul_two_mul_right, modP_two_mul, ih (u / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one u with h | h
      · rw [h, clMul_zero_right, modP_zero]; rfl
      · rw [h, clMul_one_right, hc]; rfl

theorem modP_clMul7_xor (B r : ℕ) : modP (clMul 7 B ^^^ r) = modP r := by
  rw [modP_xor, modP_clMul_seven]
  generalize modP r = p
  rcases p with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem modP_one : modP 1 = (true, false) := by
  rw [modP_eq 1, show 1 / 2 = 0 by rfl, modP_zero]
  decide

theorem modP_two : modP 2 = (false, true) := by
  rw [show (2 : ℕ) = 2 * 1 by rfl, modP_two_mul, modP_one]
  rfl

theorem modP_three : modP 3 = (true, true) := by
  rw [show (3 : ℕ) = 1 ^^^ 2 by decide, modP_xor, modP_one, modP_two]
  rfl

theorem modP_ten : modP 10 = (true, true) := by
  rw [show (10 : ℕ) = 2 ^^^ (2 * (2 * 2)) by decide, modP_xor, modP_two_mul, modP_two_mul,
    modP_two]
  rfl

theorem modP_175 : modP 175 = (false, false) := by
  rw [show (175 : ℕ) = clMul 7 57 by rw [clMul_seven]; decide]
  exact modP_clMul_seven 57

theorem modP_845 : modP 845 = (false, false) := by
  rw [show (845 : ℕ) = clMul 7 175 by rw [clMul_seven]; decide]
  exact modP_clMul_seven 175

/-! ### Part 4: Quartic expansion `expand4` (evaluating `A(x)` at `x^4`) -/

def expand4 (n : ℕ) : ℕ :=
  if n = 0 then 0
  else (n % 2) ^^^ (16 * expand4 (n / 2))
termination_by n
decreasing_by omega

theorem expand4_zero : expand4 0 = 0 := by
  unfold expand4; simp

theorem expand4_eq (n : ℕ) : expand4 n = (n % 2) ^^^ (16 * expand4 (n / 2)) := by
  by_cases hn : n = 0
  · subst hn
    rw [show 0 / 2 = 0 by rfl, expand4_zero, show 0 % 2 = 0 by rfl, Nat.mul_zero, zero_xor]
  · conv_lhs => unfold expand4
    rw [if_neg hn]

theorem expand4_two_mul (n : ℕ) : expand4 (2 * n) = 16 * expand4 n := by
  rw [expand4_eq (2 * n), show (2 * n) % 2 = 0 by omega, show 2 * n / 2 = n by omega, zero_xor]

theorem expand4_four_mul (n : ℕ) : expand4 (4 * n) = 256 * expand4 n := by
  rw [show 4 * n = 2 * (2 * n) by ring, expand4_two_mul, expand4_two_mul]
  ring

theorem expand4_xor (a b : ℕ) : expand4 (a ^^^ b) = expand4 a ^^^ expand4 b := by
  have main : ∀ s a b, a + b = s → expand4 (a ^^^ b) = expand4 a ^^^ expand4 b := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro a b hs
      by_cases h0 : a = 0 ∧ b = 0
      · rcases h0 with ⟨rfl, rfl⟩
        rw [zero_xor, expand4_zero, zero_xor]
      · have hlt : a / 2 + b / 2 < s := by omega
        rw [expand4_eq (a ^^^ b), expand4_eq a, expand4_eq b, div_two_xor,
          ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl, sixteen_mul_xor]
        have hlow : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
          rw [mod_two_xor]
          rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
          simp only [ha, hb] <;> decide
        rw [hlow, xor_four]
  exact main (a + b) a b rfl

theorem expand4_one : expand4 1 = 1 := by
  rw [expand4_eq 1, show 1 / 2 = 0 by rfl, expand4_zero]
  decide

theorem expand4_two : expand4 2 = 16 := by
  rw [show (2 : ℕ) = 2 * 1 by rfl, expand4_two_mul, expand4_one, Nat.mul_one]

theorem expand4_three : expand4 3 = 17 := by
  rw [show (3 : ℕ) = 1 ^^^ 2 by decide, expand4_xor, expand4_one, expand4_two]
  decide

theorem clMul_expand4_0 (M : ℕ) : clMul M (expand4 0) = 0 := by
  rw [expand4_zero, clMul_zero_right]

theorem clMul_expand4_1 (M : ℕ) : clMul M (expand4 1) = M := by
  rw [expand4_one, clMul_one_right]

theorem clMul_expand4_2 (M : ℕ) : clMul M (expand4 2) = 16 * M := by
  rw [expand4_two, show (16 : ℕ) = 16 * 1 by rfl, clMul_16_mul_right, clMul_one_right]

theorem clMul_expand4_3 (M : ℕ) : clMul M (expand4 3) = M ^^^ (16 * M) := by
  rw [expand4_three, show (17 : ℕ) = 1 ^^^ 16 by decide, clMul_xor_right, clMul_one_right,
    show (16 : ℕ) = 16 * 1 by rfl, clMul_16_mul_right, clMul_one_right]

theorem expand4_testBit : ∀ i n, (expand4 n).testBit (4 * i) = n.testBit i
  | 0, n => by
    rw [expand4_eq n, Nat.mul_zero, Nat.testBit_xor,
      show 16 * expand4 (n / 2) = 2 * (8 * expand4 (n / 2)) by ring, testBit_two_mul_zero,
      Nat.testBit_zero, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp only [h] <;> decide
  | i + 1, n => by
    have hdiv16 : expand4 n / 16 = expand4 (n / 2) := by
      rw [expand4_eq n]
      have hr : n % 2 < 2 := by omega
      rw [show 16 * expand4 (n / 2) = 2 * (8 * expand4 (n / 2)) by ring,
        xor_eq_add_of_lt_two hr]
      omega
    have hstep : (expand4 n).testBit (4 * (i + 1)) = (expand4 n / 16).testBit (4 * i) := by
      rw [show 4 * (i + 1) = (((4 * i + 1) + 1) + 1) + 1 by omega,
        ← Nat.testBit_div_two, ← Nat.testBit_div_two, ← Nat.testBit_div_two,
        ← Nat.testBit_div_two]
      congr 1
      omega
    rw [hstep, hdiv16, expand4_testBit i (n / 2), Nat.testBit_div_two]

theorem expand4_injective {a b : ℕ} (h : expand4 a = expand4 b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← expand4_testBit i a, ← expand4_testBit i b, h]

theorem clMul_expand4_clMul7 (M B : ℕ) :
    clMul M (expand4 (clMul 7 B)) = clMul (M ^^^ (16 * M) ^^^ (256 * M)) (expand4 B) := by
  rw [clMul_seven, expand4_xor, expand4_xor, expand4_two_mul, expand4_four_mul,
    clMul_xor_right, clMul_xor_right, clMul_16_mul_right, clMul_256_mul_right,
    clMul_xor_left, clMul_xor_left]

/-! ### Part 5: Affine symbolic stepper for `CL7` -/

def symStep (PQ : ℕ × ℕ) : ℕ × ℕ :=
  if PQ.1 % 2 = 0 then (PQ.1 / 2, PQ.2 / 2)
  else ((PQ.1 ^^^ (2 * PQ.1) ^^^ (4 * PQ.1) ^^^ 1) / 2,
        (PQ.2 ^^^ (2 * PQ.2) ^^^ (4 * PQ.2)) / 2)

def symValid : ℕ → ℕ × ℕ → Bool
  | 0, _ => true
  | k + 1, PQ => (PQ.2 % 2 == 0) && symValid k (symStep PQ)

theorem CL7_affine (P Q u : ℕ) (hQ : Q % 2 = 0) :
    CL7 (P ^^^ clMul Q u) = (symStep (P, Q)).1 ^^^ clMul (symStep (P, Q)).2 u := by
  have hQu : clMul Q u % 2 = 0 := clMul_even_mod_two Q u hQ
  have hmod : (P ^^^ clMul Q u) % 2 = P % 2 := by
    rw [mod_two_xor, hQu]
    rcases Nat.mod_two_eq_zero_or_one P with h | h <;> simp only [h] <;> decide
  by_cases hP : P % 2 = 0
  · have hCL : CL7 (P ^^^ clMul Q u) = (P ^^^ clMul Q u) / 2 := by
      unfold CL7; rw [if_pos (by omega)]
    have hsym : symStep (P, Q) = (P / 2, Q / 2) := by
      unfold symStep; dsimp only; rw [if_pos hP]
    rw [hCL, hsym]
    dsimp only
    rw [div_two_xor, clMul_even_div_two Q u hQ]
  · have hCL : CL7 (P ^^^ clMul Q u) =
        ((P ^^^ clMul Q u) ^^^ (2 * (P ^^^ clMul Q u)) ^^^
          (4 * (P ^^^ clMul Q u)) ^^^ 1) / 2 := by
      unfold CL7; rw [if_neg (by omega)]
    have hsym : symStep (P, Q) =
        ((P ^^^ (2 * P) ^^^ (4 * P) ^^^ 1) / 2, (Q ^^^ (2 * Q) ^^^ (4 * Q)) / 2) := by
      unfold symStep; dsimp only; rw [if_neg hP]
    have hQ' : (Q ^^^ (2 * Q) ^^^ (4 * Q)) % 2 = 0 := by
      rw [mod_two_xor, mod_two_xor, hQ, show (2 * Q) % 2 = 0 by omega,
        show (4 * Q) % 2 = 0 by omega]
      decide
    have hnum :
        (P ^^^ clMul Q u) ^^^ (2 * (P ^^^ clMul Q u)) ^^^ (4 * (P ^^^ clMul Q u)) ^^^ 1 =
        (P ^^^ (2 * P) ^^^ (4 * P) ^^^ 1) ^^^ clMul (Q ^^^ (2 * Q) ^^^ (4 * Q)) u := by
      rw [two_mul_xor, four_mul_xor, ← clMul_two_mul_left, ← clMul_four_mul_left]
      rw [xor_four P, xor_four (P ^^^ (2 * P)), ← clMul_xor_left, ← clMul_xor_left]
      rw [xor_right_comm ((P ^^^ (2 * P)) ^^^ (4 * P))]
    rw [hCL, hsym]
    dsimp only
    rw [hnum, div_two_xor, clMul_even_div_two _ u hQ']

theorem CL7_iter_affine : ∀ (k : ℕ) (PQ : ℕ × ℕ) (u : ℕ),
    symValid k PQ = true →
    CL7^[k] (PQ.1 ^^^ clMul PQ.2 u) =
      (symStep^[k] PQ).1 ^^^ clMul (symStep^[k] PQ).2 u
  | 0, _, _, _ => rfl
  | k + 1, (P, Q), u, hv => by
    simp only [symValid, Bool.and_eq_true, beq_iff_eq] at hv
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    dsimp only
    rw [CL7_affine P Q u hv.1]
    exact CL7_iter_affine k (symStep (P, Q)) u hv.2

theorem transition_mod2 (C_in M_in k C_out M_out c_out P_in Q_in P_out Q_out B : ℕ)
    (hPin : C_in ^^^ clMul M_in (expand4 1) = P_in)
    (hQin : 16 * M_in = Q_in)
    (hvalid : symValid k (P_in, Q_in) = true)
    (hstep : symStep^[k] (P_in, Q_in) = (P_out, Q_out))
    (hPout : P_out = C_out ^^^ clMul M_out (expand4 c_out))
    (hQout : Q_out = M_out ^^^ (16 * M_out) ^^^ (256 * M_out)) :
    CL7^[k] (C_in ^^^ clMul M_in (expand4 (1 + 2 * B))) =
      C_out ^^^ clMul M_out (expand4 (clMul 7 B ^^^ c_out)) := by
  have h1 : C_in ^^^ clMul M_in (expand4 (1 + 2 * B)) = P_in ^^^ clMul Q_in (expand4 B) := by
    rw [← one_xor_two_mul, expand4_xor, expand4_two_mul, clMul_xor_right,
      clMul_16_mul_right, ← xor_assoc, hPin, hQin]
  rw [h1, CL7_iter_affine k (P_in, Q_in) (expand4 B) hvalid, hstep]
  dsimp only
  rw [hPout, hQout, ← clMul_expand4_clMul7, xor_assoc, ← clMul_xor_right, ← expand4_xor,
    xor_comm c_out]

theorem transition_mod4 (C_in M_in r k C_out M_out c_out P_in Q_in P_out Q_out B : ℕ)
    (hr : r < 4)
    (hPin : C_in ^^^ clMul M_in (expand4 r) = P_in)
    (hQin : 256 * M_in = Q_in)
    (hvalid : symValid k (P_in, Q_in) = true)
    (hstep : symStep^[k] (P_in, Q_in) = (P_out, Q_out))
    (hPout : P_out = C_out ^^^ clMul M_out (expand4 c_out))
    (hQout : Q_out = M_out ^^^ (16 * M_out) ^^^ (256 * M_out)) :
    CL7^[k] (C_in ^^^ clMul M_in (expand4 (r + 4 * B))) =
      C_out ^^^ clMul M_out (expand4 (clMul 7 B ^^^ c_out)) := by
  have h1 : C_in ^^^ clMul M_in (expand4 (r + 4 * B)) = P_in ^^^ clMul Q_in (expand4 B) := by
    rw [← xor_eq_add_of_lt_four hr, expand4_xor, expand4_four_mul, clMul_xor_right,
      clMul_256_mul_right, ← xor_assoc, hPin, hQin]
  rw [h1, CL7_iter_affine k (P_in, Q_in) (expand4 B) hvalid, hstep]
  dsimp only
  rw [hPout, hQout, ← clMul_expand4_clMul7, xor_assoc, ← clMul_xor_right, ← expand4_xor,
    xor_comm c_out]

/-! ### Part 6: The 3-state invariant family inside the `CL7`-orbit of `71` -/

inductive State where
  | s0
  | s1
  | s2
  deriving DecidableEq

def lift : State × ℕ → ℕ
  | (.s0, A) => 10 ^^^ clMul 175 (expand4 A)
  | (.s1, A) => 2 ^^^ clMul 845 (expand4 A)
  | (.s2, A) => 1 ^^^ clMul 845 (expand4 A)

theorem modP_lift_s0 (A : ℕ) : modP (lift (.s0, A)) = (true, true) := by
  simp only [lift]
  rw [modP_xor, modP_ten, modP_clMul_of_zero modP_175]
  rfl

theorem modP_lift_s1 (A : ℕ) : modP (lift (.s1, A)) = (false, true) := by
  simp only [lift]
  rw [modP_xor, modP_two, modP_clMul_of_zero modP_845]
  rfl

theorem modP_lift_s2 (A : ℕ) : modP (lift (.s2, A)) = (true, false) := by
  simp only [lift]
  rw [modP_xor, modP_one, modP_clMul_of_zero modP_845]
  rfl

theorem lift_injective : Function.Injective lift := by
  rintro ⟨s1, A1⟩ ⟨s2, A2⟩ h
  have hm := congrArg modP h
  cases s1 <;> cases s2
  · simp only [lift] at h
    have h1 := clMul_injective_of_odd (by decide : 175 % 2 = 1) (xor_cancel_left h)
    rw [expand4_injective h1]
  · rw [modP_lift_s0, modP_lift_s1] at hm; exact absurd hm (by decide)
  · rw [modP_lift_s0, modP_lift_s2] at hm; exact absurd hm (by decide)
  · rw [modP_lift_s1, modP_lift_s0] at hm; exact absurd hm (by decide)
  · simp only [lift] at h
    have h1 := clMul_injective_of_odd (by decide : 845 % 2 = 1) (xor_cancel_left h)
    rw [expand4_injective h1]
  · rw [modP_lift_s1, modP_lift_s2] at hm; exact absurd hm (by decide)
  · rw [modP_lift_s2, modP_lift_s0] at hm; exact absurd hm (by decide)
  · rw [modP_lift_s2, modP_lift_s1] at hm; exact absurd hm (by decide)
  · simp only [lift] at h
    have h1 := clMul_injective_of_odd (by decide : 845 % 2 = 1) (xor_cancel_left h)
    rw [expand4_injective h1]

def step3 : State × ℕ → State × ℕ
  | (.s0, A) =>
    if A % 2 = 1 then (.s0, clMul 7 (A / 2) ^^^ 2)
    else if A % 4 = 0 then (.s0, clMul 7 (A / 4))
    else (.s1, clMul 7 (A / 4) ^^^ 3)
  | (.s1, A) =>
    if A % 4 = 0 then (.s1, clMul 7 (A / 4))
    else if A % 4 = 1 then (.s0, clMul 7 (A / 4) ^^^ 1)
    else if A % 4 = 2 then (.s0, clMul 7 (A / 4) ^^^ 3)
    else (.s2, clMul 7 (A / 4) ^^^ 2)
  | (.s2, A) =>
    if A % 4 = 0 then (.s2, clMul 7 (A / 4))
    else if A % 4 = 1 then (.s0, clMul 7 (A / 4) ^^^ 1)
    else if A % 4 = 2 then (.s0, clMul 7 (A / 4) ^^^ 3)
    else (.s1, clMul 7 (A / 4) ^^^ 2)

def step3Steps : State × ℕ → ℕ
  | (.s0, A) => if A % 2 = 1 then 4 else 8
  | (.s1, _) => 8
  | (.s2, _) => 8

theorem lift_step3 (x : State × ℕ) : CL7^[step3Steps x] (lift x) = lift (step3 x) := by
  rcases x with ⟨s, A⟩
  cases s with
  | s0 =>
    by_cases h2 : A % 2 = 1
    · have hA : A = 1 + 2 * (A / 2) := by omega
      simp only [step3, step3Steps, if_pos h2, lift]
      conv_lhs => rw [hA]
      exact transition_mod2 10 175 4 10 175 2 165 2800 2810 42335 (A / 2)
        (by rw [clMul_expand4_1]; decide) rfl (by decide +kernel) (by decide +kernel)
        (by rw [clMul_expand4_2]; decide) (by decide)
    · by_cases h4 : A % 4 = 0
      · have hA : A = 0 + 4 * (A / 4) := by omega
        simp only [step3, step3Steps, if_neg h2, if_pos h4, lift]
        conv_lhs => rw [hA]
        rw [← xor_zero (clMul 7 (A / 4))]
        exact transition_mod4 10 175 0 8 10 175 0 10 44800 10 42335 (A / 4) (by omega)
          (by rw [clMul_expand4_0]; decide) rfl (by decide +kernel) (by decide +kernel)
          (by rw [clMul_expand4_0]; decide) (by decide)
      · have hA : A = 2 + 4 * (A / 4) := by omega
        simp only [step3, step3Steps, if_neg h2, if_neg h4, lift]
        conv_lhs => rw [hA]
        exact transition_mod4 10 175 2 8 2 845 3 2810 44800 14239 227997 (A / 4) (by omega)
          (by rw [clMul_expand4_2]; decide) rfl (by decide +kernel) (by decide +kernel)
          (by rw [clMul_expand4_3]; decide) (by decide)
  | s1 =>
    by_cases h0 : A % 4 = 0
    · have hA : A = 0 + 4 * (A / 4) := by omega
      simp only [step3, step3Steps, if_pos h0, lift]
      conv_lhs => rw [hA]
      rw [← xor_zero (clMul 7 (A / 4))]
      exact transition_mod4 2 845 0 8 2 845 0 2 216320 2 227997 (A / 4) (by omega)
        (by rw [clMul_expand4_0]; decide) rfl (by decide +kernel) (by decide +kernel)
        (by rw [clMul_expand4_0]; decide) (by decide)
    · by_cases h1 : A % 4 = 1
      · have hA : A = 1 + 4 * (A / 4) := by omega
        simp only [step3, step3Steps, if_neg h0, if_pos h1, lift]
        conv_lhs => rw [hA]
        exact transition_mod4 2 845 1 8 10 175 1 847 216320 165 42335 (A / 4) (by omega)
          (by rw [clMul_expand4_1]; decide) rfl (by decide +kernel) (by decide +kernel)
          (by rw [clMul_expand4_1]; decide) (by decide)
      · by_cases h2 : A % 4 = 2
        · have hA : A = 2 + 4 * (A / 4) := by omega
          simp only [step3, step3Steps, if_neg h0, if_neg h1, if_pos h2, lift]
          conv_lhs => rw [hA]
          exact transition_mod4 2 845 2 8 10 175 3 13522 216320 2645 42335 (A / 4) (by omega)
            (by rw [clMul_expand4_2]; decide) rfl (by decide +kernel) (by decide +kernel)
            (by rw [clMul_expand4_3]; decide) (by decide)
        · have hA : A = 3 + 4 * (A / 4) := by omega
          simp only [step3, step3Steps, if_neg h0, if_neg h1, if_neg h2, lift]
          conv_lhs => rw [hA]
          exact transition_mod4 2 845 3 8 1 845 2 14239 216320 13521 227997 (A / 4) (by omega)
            (by rw [clMul_expand4_3]; decide) rfl (by decide +kernel) (by decide +kernel)
            (by rw [clMul_expand4_2]; decide) (by decide)
  | s2 =>
    by_cases h0 : A % 4 = 0
    · have hA : A = 0 + 4 * (A / 4) := by omega
      simp only [step3, step3Steps, if_pos h0, lift]
      conv_lhs => rw [hA]
      rw [← xor_zero (clMul 7 (A / 4))]
      exact transition_mod4 1 845 0 8 1 845 0 1 216320 1 227997 (A / 4) (by omega)
        (by rw [clMul_expand4_0]; decide) rfl (by decide +kernel) (by decide +kernel)
        (by rw [clMul_expand4_0]; decide) (by decide)
    · by_cases h1 : A % 4 = 1
      · have hA : A = 1 + 4 * (A / 4) := by omega
        simp only [step3, step3Steps, if_neg h0, if_pos h1, lift]
        conv_lhs => rw [hA]
        exact transition_mod4 1 845 1 8 10 175 1 844 216320 165 42335 (A / 4) (by omega)
          (by rw [clMul_expand4_1]; decide) rfl (by decide +kernel) (by decide +kernel)
          (by rw [clMul_expand4_1]; decide) (by decide)
      · by_cases h2 : A % 4 = 2
        · have hA : A = 2 + 4 * (A / 4) := by omega
          simp only [step3, step3Steps, if_neg h0, if_neg h1, if_pos h2, lift]
          conv_lhs => rw [hA]
          exact transition_mod4 1 845 2 8 10 175 3 13521 216320 2645 42335 (A / 4) (by omega)
            (by rw [clMul_expand4_2]; decide) rfl (by decide +kernel) (by decide +kernel)
            (by rw [clMul_expand4_3]; decide) (by decide)
        · have hA : A = 3 + 4 * (A / 4) := by omega
          simp only [step3, step3Steps, if_neg h0, if_neg h1, if_neg h2, lift]
          conv_lhs => rw [hA]
          exact transition_mod4 1 845 3 8 2 845 2 14236 216320 13522 227997 (A / 4) (by omega)
            (by rw [clMul_expand4_3]; decide) rfl (by decide +kernel) (by decide +kernel)
            (by rw [clMul_expand4_2]; decide) (by decide)

/-! ### Part 7: The 2-state quotient `step2`, injectivity, and non-periodicity -/

def proj : State × ℕ → Bool × ℕ
  | (.s0, A) => (false, A)
  | (.s1, A) => (true, A)
  | (.s2, A) => (true, A)

def step2 : Bool × ℕ → Bool × ℕ
  | (false, A) =>
    if A % 2 = 1 then (false, clMul 7 (A / 2) ^^^ 2)
    else if A % 4 = 0 then (false, clMul 7 (A / 4))
    else (true, clMul 7 (A / 4) ^^^ 3)
  | (true, A) =>
    if A % 4 = 0 then (true, clMul 7 (A / 4))
    else if A % 4 = 1 then (false, clMul 7 (A / 4) ^^^ 1)
    else if A % 4 = 2 then (false, clMul 7 (A / 4) ^^^ 3)
    else (true, clMul 7 (A / 4) ^^^ 2)

theorem proj_step3 (x : State × ℕ) : proj (step3 x) = step2 (proj x) := by
  rcases x with ⟨s, A⟩
  cases s with
  | s0 =>
    by_cases h2 : A % 2 = 1
    · simp only [proj, step3, step2, if_pos h2]
    · by_cases h4 : A % 4 = 0
      · simp only [proj, step3, step2, if_neg h2, if_pos h4]
      · simp only [proj, step3, step2, if_neg h2, if_neg h4]
  | s1 =>
    by_cases h0 : A % 4 = 0
    · simp only [proj, step3, step2, if_pos h0]
    · by_cases h1 : A % 4 = 1
      · simp only [proj, step3, step2, if_neg h0, if_pos h1]
      · by_cases h2 : A % 4 = 2
        · simp only [proj, step3, step2, if_neg h0, if_neg h1, if_pos h2]
        · simp only [proj, step3, step2, if_neg h0, if_neg h1, if_neg h2]
  | s2 =>
    by_cases h0 : A % 4 = 0
    · simp only [proj, step3, step2, if_pos h0]
    · by_cases h1 : A % 4 = 1
      · simp only [proj, step3, step2, if_neg h0, if_pos h1]
      · by_cases h2 : A % 4 = 2
        · simp only [proj, step3, step2, if_neg h0, if_neg h1, if_pos h2]
        · simp only [proj, step3, step2, if_neg h0, if_neg h1, if_neg h2]

theorem proj_step3_iter (i : ℕ) (x : State × ℕ) :
    proj (step3^[i] x) = step2^[i] (proj x) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, proj_step3]

inductive Branch where
  | f1 | f0 | f2 | t0 | t1 | t2 | t3
  deriving DecidableEq

def branchOf : Bool × ℕ → Branch
  | (false, A) =>
    if A % 2 = 1 then .f1
    else if A % 4 = 0 then .f0
    else .f2
  | (true, A) =>
    if A % 4 = 0 then .t0
    else if A % 4 = 1 then .t1
    else if A % 4 = 2 then .t2
    else .t3

def sig (y : Bool × ℕ) : Bool × (Bool × Bool) := (y.1, modP y.2)

def sigOfBranch : Branch → Bool × (Bool × Bool)
  | .f1 => (false, (false, true))
  | .f0 => (false, (false, false))
  | .f2 => (true,  (true, true))
  | .t0 => (true,  (false, false))
  | .t1 => (false, (true, false))
  | .t2 => (false, (true, true))
  | .t3 => (true,  (false, true))

theorem sigOfBranch_injective {b1 b2 : Branch}
    (h : sigOfBranch b1 = sigOfBranch b2) : b1 = b2 := by
  cases b1 <;> cases b2 <;> first | rfl | exact absurd h (by decide)

theorem sigOfBranch_ne_true_one (b : Branch) : sigOfBranch b ≠ (true, (true, false)) := by
  cases b <;> decide

theorem branchOf_eq_spec (x : Bool × ℕ) :
    match branchOf x with
    | .f1 => x.1 = false ∧ x.2 % 2 = 1 ∧ step2 x = (false, clMul 7 (x.2 / 2) ^^^ 2)
    | .f0 => x.1 = false ∧ x.2 % 4 = 0 ∧ step2 x = (false, clMul 7 (x.2 / 4))
    | .f2 => x.1 = false ∧ x.2 % 4 = 2 ∧ step2 x = (true, clMul 7 (x.2 / 4) ^^^ 3)
    | .t0 => x.1 = true  ∧ x.2 % 4 = 0 ∧ step2 x = (true, clMul 7 (x.2 / 4))
    | .t1 => x.1 = true  ∧ x.2 % 4 = 1 ∧ step2 x = (false, clMul 7 (x.2 / 4) ^^^ 1)
    | .t2 => x.1 = true  ∧ x.2 % 4 = 2 ∧ step2 x = (false, clMul 7 (x.2 / 4) ^^^ 3)
    | .t3 => x.1 = true  ∧ x.2 % 4 = 3 ∧ step2 x = (true, clMul 7 (x.2 / 4) ^^^ 2) := by
  rcases x with ⟨b, A⟩
  cases b with
  | false =>
    by_cases h2 : A % 2 = 1
    · have hb : branchOf (false, A) = .f1 := by simp only [branchOf, if_pos h2]
      rw [hb]; dsimp only
      exact ⟨rfl, h2, by simp only [step2, if_pos h2]⟩
    · by_cases h4 : A % 4 = 0
      · have hb : branchOf (false, A) = .f0 := by simp only [branchOf, if_neg h2, if_pos h4]
        rw [hb]; dsimp only
        exact ⟨rfl, h4, by simp only [step2, if_neg h2, if_pos h4]⟩
      · have hb : branchOf (false, A) = .f2 := by simp only [branchOf, if_neg h2, if_neg h4]
        rw [hb]; dsimp only
        exact ⟨rfl, by omega, by simp only [step2, if_neg h2, if_neg h4]⟩
  | true =>
    by_cases h0 : A % 4 = 0
    · have hb : branchOf (true, A) = .t0 := by simp only [branchOf, if_pos h0]
      rw [hb]; dsimp only
      exact ⟨rfl, h0, by simp only [step2, if_pos h0]⟩
    · by_cases h1 : A % 4 = 1
      · have hb : branchOf (true, A) = .t1 := by simp only [branchOf, if_neg h0, if_pos h1]
        rw [hb]; dsimp only
        exact ⟨rfl, h1, by simp only [step2, if_neg h0, if_pos h1]⟩
      · by_cases h2 : A % 4 = 2
        · have hb : branchOf (true, A) = .t2 := by
            simp only [branchOf, if_neg h0, if_neg h1, if_pos h2]
          rw [hb]; dsimp only
          exact ⟨rfl, h2, by simp only [step2, if_neg h0, if_neg h1, if_pos h2]⟩
        · have hb : branchOf (true, A) = .t3 := by
            simp only [branchOf, if_neg h0, if_neg h1, if_neg h2]
          rw [hb]; dsimp only
          exact ⟨rfl, by omega, by simp only [step2, if_neg h0, if_neg h1, if_neg h2]⟩

theorem sig_step2 (x : Bool × ℕ) : sig (step2 x) = sigOfBranch (branchOf x) := by
  have h := branchOf_eq_spec x
  cases hb : branchOf x <;> rw [hb] at h <;> dsimp only at h
  · rw [h.2.2]; dsimp only [sig, sigOfBranch]; rw [modP_clMul7_xor, modP_two]
  · rw [h.2.2]; dsimp only [sig, sigOfBranch]; rw [modP_clMul_seven]
  · rw [h.2.2]; dsimp only [sig, sigOfBranch]; rw [modP_clMul7_xor, modP_three]
  · rw [h.2.2]; dsimp only [sig, sigOfBranch]; rw [modP_clMul_seven]
  · rw [h.2.2]; dsimp only [sig, sigOfBranch]; rw [modP_clMul7_xor, modP_one]
  · rw [h.2.2]; dsimp only [sig, sigOfBranch]; rw [modP_clMul7_xor, modP_three]
  · rw [h.2.2]; dsimp only [sig, sigOfBranch]; rw [modP_clMul7_xor, modP_two]

theorem clMul7_xor_eq_iff (B1 B2 r : ℕ) :
    clMul 7 B1 ^^^ r = clMul 7 B2 ^^^ r ↔ B1 = B2 := by
  constructor
  · intro h
    rw [xor_comm (clMul 7 B1) r, xor_comm (clMul 7 B2) r] at h
    exact clMul_injective_of_odd (by decide : 7 % 2 = 1) (xor_cancel_left h)
  · rintro rfl; rfl

theorem step2_injective : Function.Injective step2 := by
  intro x y h
  have hb : branchOf x = branchOf y :=
    sigOfBranch_injective (by rw [← sig_step2, ← sig_step2, h])
  have hx := branchOf_eq_spec x
  have hy := branchOf_eq_spec y
  cases hbx : branchOf x
  · have hby : branchOf y = .f1 := hb.symm.trans hbx
    rw [hbx] at hx; rw [hby] at hy; dsimp only at hx hy
    rcases hx with ⟨hx1, hx2, hx3⟩; rcases hy with ⟨hy1, hy2, hy3⟩
    rw [hx3, hy3] at h
    have hdiv : x.2 / 2 = y.2 / 2 := (clMul7_xor_eq_iff _ _ _).mp (congrArg Prod.snd h)
    exact Prod.ext (hx1.trans hy1.symm) (by omega)
  · have hby : branchOf y = .f0 := hb.symm.trans hbx
    rw [hbx] at hx; rw [hby] at hy; dsimp only at hx hy
    rcases hx with ⟨hx1, hx2, hx3⟩; rcases hy with ⟨hy1, hy2, hy3⟩
    rw [hx3, hy3] at h
    have hdiv : x.2 / 4 = y.2 / 4 :=
      clMul_injective_of_odd (by decide : 7 % 2 = 1) (congrArg Prod.snd h)
    exact Prod.ext (hx1.trans hy1.symm) (by omega)
  · have hby : branchOf y = .f2 := hb.symm.trans hbx
    rw [hbx] at hx; rw [hby] at hy; dsimp only at hx hy
    rcases hx with ⟨hx1, hx2, hx3⟩; rcases hy with ⟨hy1, hy2, hy3⟩
    rw [hx3, hy3] at h
    have hdiv : x.2 / 4 = y.2 / 4 := (clMul7_xor_eq_iff _ _ _).mp (congrArg Prod.snd h)
    exact Prod.ext (hx1.trans hy1.symm) (by omega)
  · have hby : branchOf y = .t0 := hb.symm.trans hbx
    rw [hbx] at hx; rw [hby] at hy; dsimp only at hx hy
    rcases hx with ⟨hx1, hx2, hx3⟩; rcases hy with ⟨hy1, hy2, hy3⟩
    rw [hx3, hy3] at h
    have hdiv : x.2 / 4 = y.2 / 4 :=
      clMul_injective_of_odd (by decide : 7 % 2 = 1) (congrArg Prod.snd h)
    exact Prod.ext (hx1.trans hy1.symm) (by omega)
  · have hby : branchOf y = .t1 := hb.symm.trans hbx
    rw [hbx] at hx; rw [hby] at hy; dsimp only at hx hy
    rcases hx with ⟨hx1, hx2, hx3⟩; rcases hy with ⟨hy1, hy2, hy3⟩
    rw [hx3, hy3] at h
    have hdiv : x.2 / 4 = y.2 / 4 := (clMul7_xor_eq_iff _ _ _).mp (congrArg Prod.snd h)
    exact Prod.ext (hx1.trans hy1.symm) (by omega)
  · have hby : branchOf y = .t2 := hb.symm.trans hbx
    rw [hbx] at hx; rw [hby] at hy; dsimp only at hx hy
    rcases hx with ⟨hx1, hx2, hx3⟩; rcases hy with ⟨hy1, hy2, hy3⟩
    rw [hx3, hy3] at h
    have hdiv : x.2 / 4 = y.2 / 4 := (clMul7_xor_eq_iff _ _ _).mp (congrArg Prod.snd h)
    exact Prod.ext (hx1.trans hy1.symm) (by omega)
  · have hby : branchOf y = .t3 := hb.symm.trans hbx
    rw [hbx] at hx; rw [hby] at hy; dsimp only at hx hy
    rcases hx with ⟨hx1, hx2, hx3⟩; rcases hy with ⟨hy1, hy2, hy3⟩
    rw [hx3, hy3] at h
    have hdiv : x.2 / 4 = y.2 / 4 := (clMul7_xor_eq_iff _ _ _).mp (congrArg Prod.snd h)
    exact Prod.ext (hx1.trans hy1.symm) (by omega)

theorem step2_ne_true_one (x : Bool × ℕ) : step2 x ≠ (true, 1) := by
  intro h
  have hs := congrArg sig h
  rw [sig_step2] at hs
  have h1 : sig (true, 1) = (true, (true, false)) := by dsimp only [sig]; rw [modP_one]
  rw [h1] at hs
  exact sigOfBranch_ne_true_one (branchOf x) hs

theorem step2_true_one : step2 (true, 1) = (false, 1) := by
  simp [step2, clMul_zero_right]

theorem step2_false_one : step2 (false, 1) = (false, 2) := by
  simp [step2, clMul_zero_right]

theorem step2_iter_ne_start (d : ℕ) (hd : 1 ≤ d) : step2^[d] (false, 1) ≠ (false, 1) := by
  rcases d with _ | d
  · omega
  · rcases d with _ | d
    · rw [Function.iterate_one, step2_false_one]
      decide
    · intro h
      rw [Function.iterate_succ_apply'] at h
      have h' : step2 (step2^[d + 1] (false, 1)) = step2 (true, 1) := by
        rw [h, step2_true_one]
      have h1 : step2^[d + 1] (false, 1) = (true, 1) := step2_injective h'
      rw [Function.iterate_succ_apply'] at h1
      exact step2_ne_true_one (step2^[d] (false, 1)) h1

theorem step2_iter_injective : Function.Injective (fun i => step2^[i] (false, 1)) := by
  intro i j hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (by omega)
  have hcancel : ∀ n a b, step2^[n] a = step2^[n] b → a = b := by
    intro n
    induction n with
    | zero => intro a b h; exact h
    | succ n ih =>
      intro a b h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      exact ih a b (step2_injective h)
  have heq : step2^[i] (false, 1) = step2^[i] (step2^[j - i] (false, 1)) := by
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]
    exact hij
  have h0 : (false, 1) = step2^[j - i] (false, 1) := hcancel i _ _ heq
  exact step2_iter_ne_start (j - i) (by omega) h0.symm

def orbitLift (i : ℕ) : ℕ := lift (step3^[i] (.s0, 1))

theorem orbitLift_injective : Function.Injective orbitLift := by
  intro i j hij
  have h3 : step3^[i] (.s0, 1) = step3^[j] (.s0, 1) := lift_injective hij
  have h2 : step2^[i] (false, 1) = step2^[j] (false, 1) := by
    change step2^[i] (proj (.s0, 1)) = step2^[j] (proj (.s0, 1))
    rw [← proj_step3_iter i (.s0, 1), ← proj_step3_iter j (.s0, 1), h3]
  exact step2_iter_injective h2

theorem reaches_orbitLift (i : ℕ) : ∃ k, CL7^[k] 71 = orbitLift i := by
  induction i with
  | zero =>
    refine ⟨3, ?_⟩
    change CL7^[3] 71 = 10 ^^^ clMul 175 (expand4 1)
    rw [clMul_expand4_1]
    decide
  | succ i ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨step3Steps (step3^[i] (.s0, 1)) + k, ?_⟩
    rw [Function.iterate_add_apply, hk]
    change CL7^[step3Steps (step3^[i] (.s0, 1))] (lift (step3^[i] (.s0, 1))) =
      lift (step3^[i + 1] (.s0, 1))
    rw [Function.iterate_succ_apply']
    exact lift_step3 (step3^[i] (.s0, 1))

end Collatz.P.S0018Aux

open Collatz.D.CarryLessFamily Collatz.P.S0018Aux in
theorem Collatz.P.S0018 : Collatz.S.S0018 := by
  intro B
  by_contra h
  push_neg at h
  have hle : ∀ i, orbitLift i ≤ B := by
    intro i
    obtain ⟨k, hk⟩ := reaches_orbitLift i
    rw [← hk]
    exact h k
  have hmaps : ∀ i ∈ Finset.range (B + 2), orbitLift i ∈ Finset.range (B + 1) := by
    intro i _
    rw [Finset.mem_range]
    have := hle i
    omega
  have hcard : (Finset.range (B + 1)).card < (Finset.range (B + 2)).card := by simp
  obtain ⟨i1, _, i2, _, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  exact hne (orbitLift_injective heq)
