import Collatz.S.S0257

/-!
# Refutation of S0257

We exhibit an explicit counterexample `n = 479611` to `S0257`.
Along the `CL5` orbit of `479611`, the first `389` odd/even run blocks take `17997` steps
with `16930` odd steps and at most `389` even-to-odd switches, followed by an odd run of
length at least `8192 = 2^13`. Thus at `k = 17997 + 8192 = 26189`:
- `oddCount CL5 479611 26189 = 25122`,
- the number of even-to-odd switches is `m ≤ 389`, so `3 * (m + 1) ≤ 1170`,
- `(479611 + 1) ^ (3 * (m + 1)) < (2 ^ 19) ^ 1170 = 2 ^ 22230 < 2 ^ 25122`.

To make the verification fast in the Lean kernel, we work in the linearised coordinate
`toZ n = n ^^^ (2 * n) ^^^ (4 * n) ^^^ 1`, in which `2^r` consecutive odd steps act by
`z ↦ (z / 2^(2^r)) ^^^ ((z / 2^(2^r)) * 2^(2^(r+1)))` and `b` consecutive even steps act
by `z ↦ ((z ^^^ 1) / 2^b) ^^^ 1`.
-/

namespace Collatz.P.S0257NotAux

open Collatz.D.CarryLessFamily

def toZ (n : ℕ) : ℕ := n ^^^ (2 * n) ^^^ (4 * n) ^^^ 1

def switches (x k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => CL5^[i] x % 2 = 0 ∧ CL5^[i + 1] x % 2 = 1)).card

lemma cl5_add (x k l : ℕ) : CL5^[k + l] x = CL5^[l] (CL5^[k] x) := by
  rw [add_comm, Function.iterate_add_apply]

lemma oddCount_add (x k l : ℕ) :
    oddCount CL5 x (k + l) = oddCount CL5 x k + oddCount CL5 (CL5^[k] x) l := by
  induction l with
  | zero => simp [oddCount]
  | succ l ih =>
    rw [← add_assoc, oddCount, ih, cl5_add, oddCount, add_assoc]

lemma switches_succ (x k : ℕ) :
    switches x (k + 1) =
      switches x k + if CL5^[k] x % 2 = 0 ∧ CL5^[k + 1] x % 2 = 1 then 1 else 0 := by
  unfold switches
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem]
    intro h
    exact Nat.lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
  · simp

lemma switches_zero (x : ℕ) : switches x 0 = 0 := by
  unfold switches
  rw [Finset.range_zero, Finset.filter_empty, Finset.card_empty]

lemma switches_add (x k l : ℕ) :
    switches x (k + l) = switches x k + switches (CL5^[k] x) l := by
  induction l with
  | zero => simp [switches_zero]
  | succ l ih =>
    rw [← add_assoc, switches_succ, ih, switches_succ (CL5^[k] x),
      cl5_add x k l, add_assoc k l 1, cl5_add x k (l + 1), add_assoc]

lemma testBit_mul_two (n k : ℕ) :
    (2 * n).testBit k = (decide (1 ≤ k) && n.testBit (k - 1)) := by
  rw [mul_comm, show (2 : ℕ) = 2 ^ 1 by rfl, Nat.testBit_mul_two_pow]

lemma testBit_mul_four (n k : ℕ) :
    (4 * n).testBit k = (decide (2 ≤ k) && n.testBit (k - 2)) := by
  rw [mul_comm, show (4 : ℕ) = 2 ^ 2 by rfl, Nat.testBit_mul_two_pow]

lemma testBit_mul_four_right (n k : ℕ) :
    (n * 4).testBit k = (decide (2 ≤ k) && n.testBit (k - 2)) := by
  rw [show (4 : ℕ) = 2 ^ 2 by rfl, Nat.testBit_mul_two_pow]

lemma testBit_one (k : ℕ) : (1 : ℕ).testBit k = decide (k = 0) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [Nat.testBit_succ]
    simp

lemma toZ_testBit (n k : ℕ) :
    (toZ n).testBit k =
      xor (xor (xor (n.testBit k) (decide (1 ≤ k) && n.testBit (k - 1)))
        (decide (2 ≤ k) && n.testBit (k - 2))) (decide (k = 0)) := by
  simp only [toZ, Nat.testBit_xor, testBit_mul_two, testBit_mul_four, testBit_one]

lemma testBit_zero_eq_true (n : ℕ) : n.testBit 0 = true ↔ n % 2 = 1 := by
  rw [Nat.testBit_zero, decide_eq_true_eq]

lemma testBit_zero_eq_false (n : ℕ) : n.testBit 0 = false ↔ n % 2 = 0 := by
  rw [Nat.testBit_zero, decide_eq_false_iff_not]
  omega

lemma toZ_mod_two (n : ℕ) : toZ n % 2 = 0 ↔ n % 2 = 1 := by
  rw [← testBit_zero_eq_false, ← testBit_zero_eq_true, toZ_testBit]
  cases n.testBit 0 <;> simp

lemma xor_mul_two_pow (a b m : ℕ) : (a ^^^ b) * 2 ^ m = (a * 2 ^ m) ^^^ (b * 2 ^ m) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_mul_two_pow, Nat.testBit_xor]
  by_cases h : m ≤ k <;> simp [h]

lemma div_two_pow_xor (a b m : ℕ) : (a ^^^ b) / 2 ^ m = (a / 2 ^ m) ^^^ (b / 2 ^ m) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_div_two_pow, Nat.testBit_xor]

lemma toZ_cl5_odd {n : ℕ} (h : n % 2 = 1) :
    toZ (CL5 n) = (toZ n / 2) ^^^ ((toZ n / 2) * 4) := by
  have hcl : CL5 n = (n ^^^ (4 * n) ^^^ 1) / 2 := by simp [CL5, h]
  have hn0 : n.testBit 0 = true := (testBit_zero_eq_true n).mpr h
  rw [hcl]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [toZ_testBit, Nat.testBit_xor, testBit_mul_four_right]
  have hdiv : ∀ j, ((n ^^^ (4 * n) ^^^ 1) / 2).testBit j =
      xor (n.testBit (j + 1)) (decide (2 ≤ j + 1) && n.testBit (j + 1 - 2)) := by
    intro j
    rw [show (2 : ℕ) = 2 ^ 1 by rfl, Nat.testBit_div_two_pow, Nat.testBit_xor, Nat.testBit_xor,
      testBit_mul_four, testBit_one]
    simp
  have hz : ∀ j, (toZ n / 2).testBit j = (toZ n).testBit (j + 1) := by
    intro j
    rw [show (2 : ℕ) = 2 ^ 1 by rfl, Nat.testBit_div_two_pow]
  simp only [hdiv, hz, toZ_testBit]
  match k with
  | 0 =>
    simp [hn0]
  | 1 =>
    simp [hn0]
  | 2 =>
    simp [hn0]
    cases n.testBit 1 <;> cases n.testBit 2 <;> cases n.testBit 3 <;> rfl
  | k + 3 =>
    simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega,
      show 1 ≤ k + 4 by omega, show 2 ≤ k + 4 by omega,
      show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega,
      show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
      show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
      show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
      show ¬(k + 3 = 0) by omega, show ¬(k + 4 = 0) by omega, show ¬(k + 2 = 0) by omega,
      decide_true, decide_false, Bool.true_and, Bool.xor_false]
    have h1 : k + 3 + 1 = k + 4 := by omega
    have h2 : k + 2 + 1 = k + 3 := by omega
    have h3 : k + 1 + 1 = k + 2 := by omega
    simp only [h1, h2, h3]
    cases n.testBit (k + 4) <;> cases n.testBit (k + 3) <;> cases n.testBit (k + 2) <;>
      cases n.testBit (k + 1) <;> cases n.testBit k <;> rfl

lemma toZ_cl5_even {n : ℕ} (h : n % 2 = 0) :
    toZ (CL5 n) = ((toZ n ^^^ 1) / 2) ^^^ 1 := by
  have hcl : CL5 n = n / 2 := by simp [CL5, h]
  have hn0 : n.testBit 0 = false := (testBit_zero_eq_false n).mpr h
  rw [hcl]
  apply Nat.eq_of_testBit_eq
  intro k
  have hdiv : ∀ j, (n / 2).testBit j = n.testBit (j + 1) := by
    intro j
    rw [show (2 : ℕ) = 2 ^ 1 by rfl, Nat.testBit_div_two_pow]
  have hzdiv : ((toZ n ^^^ 1) / 2).testBit k = xor ((toZ n).testBit (k + 1)) (decide (k + 1 = 0)) := by
    rw [show (2 : ℕ) = 2 ^ 1 by rfl, Nat.testBit_div_two_pow, Nat.testBit_xor, testBit_one]
  rw [toZ_testBit, Nat.testBit_xor, testBit_one, hzdiv]
  simp only [hdiv, toZ_testBit]
  match k with
  | 0 => simp [hn0]
  | 1 => simp [hn0]
  | k + 2 =>
    simp only [show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega,
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega,
      show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
      show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
      show ¬(k + 2 = 0) by omega, show ¬(k + 3 = 0) by omega,
      decide_true, decide_false, Bool.true_and, Bool.xor_false]

lemma oddPow_step (r : ℕ) :
    ∀ x : ℕ, toZ x % 2 ^ (2 ^ r) = 0 →
      toZ (CL5^[2 ^ r] x) =
        (toZ x / 2 ^ (2 ^ r)) ^^^ ((toZ x / 2 ^ (2 ^ r)) * (2 ^ (2 ^ r) * 2 ^ (2 ^ r))) ∧
      oddCount CL5 x (2 ^ r) = 2 ^ r ∧
      switches x (2 ^ r) = 0 := by
  induction r with
  | zero =>
    intro x hx
    simp only [pow_zero, pow_one] at hx ⊢
    have hodd : x % 2 = 1 := (toZ_mod_two x).mp hx
    refine ⟨?_, ?_, ?_⟩
    · simpa [Function.iterate_one] using toZ_cl5_odd hodd
    · simp [oddCount, hodd]
    · unfold switches
      rw [Finset.range_one, Finset.filter_singleton]
      simp [hodd]
  | succ r ih =>
    intro x hx
    set s := 2 ^ r
    have h2r1 : 2 ^ (r + 1) = s + s := by ring
    have hp : 2 ^ (2 ^ (r + 1)) = 2 ^ s * 2 ^ s := by rw [h2r1, pow_add]
    rw [hp] at hx
    have hdiv1 : toZ x % 2 ^ s = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_right _ _) (Nat.dvd_of_mod_eq_zero hx))
    obtain ⟨hz1, ho1, hsw1⟩ := ih x hdiv1
    set q1 := toZ x / 2 ^ s
    set q := toZ x / (2 ^ s * 2 ^ s)
    have hq1_eq : q1 = q * 2 ^ s := by
      have hmul : toZ x = (2 ^ s * 2 ^ s) * q := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hx)).symm
      change toZ x / 2 ^ s = q * 2 ^ s
      rw [hmul, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
      ring
    have hz1_div : toZ (CL5^[s] x) % 2 ^ s = 0 := by
      rw [hz1, hq1_eq]
      have h1 : 2 ^ s ∣ q * 2 ^ s := dvd_mul_left _ _
      have h2 : 2 ^ s ∣ q * 2 ^ s * (2 ^ s * 2 ^ s) := dvd_mul_of_dvd_left h1 _
      apply Nat.mod_eq_zero_of_dvd
      rw [Nat.dvd_iff_mod_eq_zero]
      have : ((q * 2 ^ s) ^^^ (q * 2 ^ s * (2 ^ s * 2 ^ s))) % 2 ^ s =
          ((q * 2 ^ s) % 2 ^ s) ^^^ ((q * 2 ^ s * (2 ^ s * 2 ^ s)) % 2 ^ s) := by
        apply Nat.eq_of_testBit_eq
        intro k
        simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor]
        by_cases hk : k < s <;> simp [hk]
      rw [this, Nat.dvd_iff_mod_eq_zero.mp h1, Nat.dvd_iff_mod_eq_zero.mp h2]
      rfl
    obtain ⟨hz2, ho2, hsw2⟩ := ih (CL5^[s] x) hz1_div
    have hq2 : toZ (CL5^[s] x) / 2 ^ s = q ^^^ (q * (2 ^ s * 2 ^ s)) := by
      rw [hz1, div_two_pow_xor, hq1_eq, Nat.mul_div_cancel _ (by positivity)]
      congr 1
      rw [mul_assoc, mul_comm (2 ^ s) (2 ^ s * 2 ^ s), ← mul_assoc, Nat.mul_div_cancel _ (by positivity)]
    refine ⟨?_, ?_, ?_⟩
    · rw [hp, h2r1, cl5_add, hz2, hq2]
      have hsq : 2 ^ s * 2 ^ s = 2 ^ (2 * s) := by rw [← pow_add, two_mul]
      rw [hsq, xor_mul_two_pow, mul_assoc, ← pow_add, ← Nat.xor_assoc]
      have hcancel : (q * 2 ^ (2 * s)) ^^^ (q * 2 ^ (2 * s)) = 0 := Nat.xor_self _
      rw [Nat.xor_assoc q, hcancel, Nat.xor_zero]
      simp only [q, hsq]
    · rw [h2r1, oddCount_add, ho1, ho2]
    · rw [h2r1, switches_add, hsw1, hsw2]

def oddRunNat : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, z => some z
  | fuel + 1, a, s, z =>
    if a == 0 then some z
    else if a % 2 == 1 then
      let p := 2 ^ s
      if z % p == 0 then
        let q := z / p
        oddRunNat fuel (a / 2) (2 * s) (q ^^^ (q * (p * p)))
      else none
    else oddRunNat fuel (a / 2) (2 * s) z

lemma oddRunNat_spec :
    ∀ (fuel a r x z' : ℕ), a < 2 ^ fuel →
      oddRunNat fuel a (2 ^ r) (toZ x) = some z' →
      toZ (CL5^[a * 2 ^ r] x) = z' ∧
      oddCount CL5 x (a * 2 ^ r) = a * 2 ^ r ∧
      switches x (a * 2 ^ r) = 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro a r x z' ha h
    have ha0 : a = 0 := by omega
    subst ha0
    simp only [oddRunNat, Option.some.injEq] at h
    simp [h, oddCount, switches_zero]
  | succ fuel ih =>
    intro a r x z' ha h
    by_cases ha0 : a = 0
    · subst ha0
      simp only [oddRunNat, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      simp [h, oddCount, switches_zero]
    · have ha_ne : (a == 0) = false := beq_false_of_ne ha0
      have hdiv_lt : a / 2 < 2 ^ fuel := by
        rw [pow_succ'] at ha; omega
      have h2r : 2 * 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ']
      by_cases hpar : a % 2 = 1
      · have hpar_t : (a % 2 == 1) = true := beq_iff_eq.mpr hpar
        simp only [oddRunNat, ha_ne, Bool.false_eq_true, ↓reduceIte, hpar_t] at h
        split at h
        · rename_i hmod
          have hmod0 : toZ x % 2 ^ (2 ^ r) = 0 := beq_iff_eq.mp hmod
          obtain ⟨hz1, ho1, hsw1⟩ := oddPow_step r x hmod0
          rw [h2r, ← hz1] at h
          obtain ⟨hz2, ho2, hsw2⟩ := ih (a / 2) (r + 1) (CL5^[2 ^ r] x) z' hdiv_lt h
          have heq : a * 2 ^ r = 2 ^ r + (a / 2) * 2 ^ (r + 1) := by
            rw [pow_succ', ← mul_assoc, show 2 ^ r + a / 2 * 2 * 2 ^ r = (1 + a / 2 * 2) * 2 ^ r by ring]
            congr 1; omega
          rw [heq, cl5_add, oddCount_add, switches_add, hz2, ho1, ho2, hsw1, hsw2]
          exact ⟨rfl, rfl, rfl⟩
        · simp at h
      · have hpar_f : (a % 2 == 1) = false := beq_false_of_ne hpar
        simp only [oddRunNat, ha_ne, Bool.false_eq_true, ↓reduceIte, hpar_f] at h
        rw [h2r] at h
        obtain ⟨hz2, ho2, hsw2⟩ := ih (a / 2) (r + 1) x z' hdiv_lt h
        have heq : a * 2 ^ r = (a / 2) * 2 ^ (r + 1) := by
          rw [pow_succ', ← mul_assoc]
          congr 1; omega
        rw [heq]
        exact ⟨hz2, ho2, hsw2⟩

lemma evenRun_spec :
    ∀ (b x : ℕ), toZ x % 2 = 1 → (toZ x ^^^ 1) % 2 ^ b = 0 →
      toZ (CL5^[b] x) = ((toZ x ^^^ 1) / 2 ^ b) ^^^ 1 ∧
      oddCount CL5 x b = 0 ∧
      switches x b ≤ 1 := by
  intro b
  induction b with
  | zero =>
    intro x _ _
    have h1 : (toZ x ^^^ 1) ^^^ 1 = toZ x := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    simp [h1, oddCount, switches_zero]
  | succ b ih =>
    intro x hx1 hmod
    have heven : x % 2 = 0 := by
      by_contra h
      have h1 : x % 2 = 1 := by omega
      have := (toZ_mod_two x).mpr h1
      omega
    have hz1 : toZ (CL5 x) = ((toZ x ^^^ 1) / 2) ^^^ 1 := toZ_cl5_even heven
    have hstep : toZ (CL5 x) ^^^ 1 = (toZ x ^^^ 1) / 2 := by
      rw [hz1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    cases b with
    | zero =>
      simp only [Nat.zero_add, pow_one, Function.iterate_one]
      refine ⟨hz1, by simp [oddCount, heven], ?_⟩
      unfold switches
      calc
        ((Finset.range 1).filter (fun i => CL5^[i] x % 2 = 0 ∧ CL5^[i + 1] x % 2 = 1)).card
            ≤ (Finset.range 1).card := Finset.card_filter_le _ _
        _ = 1 := by simp
    | succ b' =>
      have hpow : 2 ^ (b' + 1 + 1) = 2 * 2 ^ (b' + 1) := by rw [pow_succ']
      rw [hpow] at hmod
      have hmod' : (toZ (CL5 x) ^^^ 1) % 2 ^ (b' + 1) = 0 := by
        rw [hstep]
        have hd : 2 * 2 ^ (b' + 1) ∣ (toZ x ^^^ 1) := Nat.dvd_of_mod_eq_zero hmod
        obtain ⟨c, hc⟩ := hd
        rw [hc, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
        exact Nat.mul_mod_right _ _
      have hdiv2 : ((toZ x ^^^ 1) / 2) % 2 = 0 := by
        have hd : 2 ∣ 2 ^ (b' + 1) := dvd_pow_self 2 (by omega)
        exact Nat.mod_eq_zero_of_dvd (dvd_trans hd (Nat.dvd_of_mod_eq_zero (hstep ▸ hmod')))
      have hcl5_z1 : toZ (CL5 x) % 2 = 1 := by
        rw [hz1, ← testBit_zero_eq_true, Nat.testBit_xor, testBit_one]
        have htb0 : ((toZ x ^^^ 1) / 2).testBit 0 = false := (testBit_zero_eq_false _).mpr hdiv2
        simp [htb0]
      have hcl5_even : CL5 x % 2 = 0 := by
        by_contra h
        have h1 : CL5 x % 2 = 1 := by omega
        have := (toZ_mod_two (CL5 x)).mpr h1
        omega
      obtain ⟨hz2, ho2, hsw2⟩ := ih (CL5 x) hcl5_z1 hmod'
      refine ⟨?_, ?_, ?_⟩
      · rw [show b' + 1 + 1 = 1 + (b' + 1) by omega, cl5_add, Function.iterate_one, hz2, hstep,
          Nat.div_div_eq_div_mul, ← hpow, show b' + 1 + 1 = 1 + (b' + 1) by omega]
      · rw [show b' + 1 + 1 = 1 + (b' + 1) by omega, oddCount_add, Function.iterate_one, ho2]
        simp [oddCount, heven]
      · rw [show b' + 1 + 1 = 1 + (b' + 1) by omega, switches_add, Function.iterate_one]
        have hsw0 : switches x 1 = 0 := by
          unfold switches
          rw [Finset.range_one, Finset.filter_singleton]
          simp [hcl5_even]
        omega

def checkBlocks : List (ℕ × ℕ) → ℕ → Option ℕ
  | [], z => some z
  | (a, b) :: rest, z =>
    if a < 65536 then
      match oddRunNat 16 a 1 z with
      | none => none
      | some z1 =>
        let p := 2 ^ b
        if z1 % 2 == 1 && (z1 ^^^ 1) % p == 0 then
          checkBlocks rest (((z1 ^^^ 1) / p) ^^^ 1)
        else none
    else none

lemma checkBlocks_spec :
    ∀ (bs : List (ℕ × ℕ)) (x z' : ℕ),
      checkBlocks bs (toZ x) = some z' →
      toZ (CL5^[(bs.map (fun p => p.1 + p.2)).sum] x) = z' ∧
      oddCount CL5 x ((bs.map (fun p => p.1 + p.2)).sum) = (bs.map Prod.fst).sum ∧
      switches x ((bs.map (fun p => p.1 + p.2)).sum) ≤ bs.length := by
  intro bs
  induction bs with
  | nil =>
    intro x z' h
    simp only [checkBlocks, Option.some.injEq] at h
    simp [h, oddCount, switches_zero]
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    intro x z' h
    simp only [checkBlocks] at h
    split at h
    · rename_i ha_lt
      cases hodd : oddRunNat 16 a 1 (toZ x) with
      | none => simp [hodd] at h
      | some z1 =>
        simp only [hodd] at h
        split at h
        · rename_i hev
          have h1 : z1 % 2 = 1 ∧ (z1 ^^^ 1) % 2 ^ b = 0 := by
            simpa [Bool.and_eq_true, beq_iff_eq] using hev
          have ha_lt' : a < 2 ^ 16 := by omega
          have hodd' : oddRunNat 16 a (2 ^ 0) (toZ x) = some z1 := by simpa using hodd
          obtain ⟨hz1, ho1, hsw1⟩ := oddRunNat_spec 16 a 0 x z1 ha_lt' hodd'
          simp only [pow_zero, mul_one] at hz1 ho1 hsw1
          rw [← hz1] at h1 h
          obtain ⟨hz2, ho2, hsw2⟩ := evenRun_spec b (CL5^[a] x) h1.1 h1.2
          rw [← hz2] at h
          obtain ⟨hz3, ho3, hsw3⟩ := ih (CL5^[b] (CL5^[a] x)) z' h
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hcl_ab : CL5^[a + b] x = CL5^[b] (CL5^[a] x) := cl5_add x a b
          refine ⟨?_, ?_, ?_⟩
          · rw [cl5_add, hcl_ab, hz3]
          · rw [oddCount_add, oddCount_add, ho1, ho2, add_zero, hcl_ab, ho3]
          · rw [switches_add, switches_add, hsw1, zero_add, hcl_ab]
            omega
        · simp at h
    · simp at h

def blocks : List (ℕ × ℕ) := [(5, 1), (1, 1), (4, 1), (2, 1), (1, 1), (1, 1), (1, 5), (2, 2), (7, 1), (3, 1), (1, 2), (2, 2), (2, 2), (1, 2), (13, 1), (6, 1), (2, 3), (1, 3), (2, 2), (2, 1), (1, 4), (4, 1), (2, 4), (24, 1), (6, 2), (1, 4), (1, 4), (45, 1), (1, 1), (1, 1), (1, 3), (1, 1), (5, 2), (3, 3), (9, 1), (2, 4), (1, 1), (1, 6), (1, 4), (74, 1), (1, 1), (1, 1), (1, 2), (2, 1), (1, 1), (1, 5), (4, 2), (1, 1), (4, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 1), (2, 3), (1, 1), (1, 5), (2, 1), (2, 1), (1, 1), (1, 2), (1, 1), (2, 1), (1, 2), (160, 1), (1, 1), (4, 2), (1, 1), (4, 1), (2, 3), (1, 1), (1, 5), (2, 1), (2, 1), (1, 1), (1, 2), (1, 1), (2, 1), (1, 3), (1, 1), (4, 2), (1, 1), (4, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 1), (2, 3), (1, 1), (1, 5), (2, 1), (2, 1), (1, 1), (1, 2), (1, 1), (2, 1), (1, 3), (1, 1), (4, 2), (1, 1), (4, 1), (2, 3), (1, 1), (1, 5), (2, 2), (319, 1), (3, 1), (1, 2), (2, 2), (2, 6), (1, 3), (1, 2), (1, 1), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (4, 1), (1, 125), (1, 2), (1, 1), (2, 2), (1, 4), (2, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (5, 1), (2, 4), (504, 1), (6, 2), (1, 4), (1, 4), (1005, 1), (1, 1), (1, 1), (1, 3), (1, 1), (5, 2), (3, 3), (9, 1), (2, 4), (1, 1), (1, 6), (1, 4), (1994, 1), (1, 1), (1, 1), (1, 2), (2, 1), (1, 1), (1, 5), (4, 2), (1, 1), (4, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 1), (2, 3), (1, 1), (1, 5), (2, 1), (2, 1), (1, 1), (1, 2), (1, 1), (2, 1), (1, 2), (4000, 1), (1, 1), (4, 2), (1, 1), (4, 1), (2, 3), (1, 1), (1, 5), (2, 1), (2, 1), (1, 1), (1, 2), (1, 1), (2, 1), (1, 3), (1, 1), (4, 2), (1, 1), (4, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 1), (2, 3), (1, 1), (1, 5), (2, 1), (2, 1), (1, 1), (1, 2), (1, 1), (2, 1), (1, 3), (1, 1), (4, 2), (1, 1), (4, 1), (2, 3), (1, 1), (1, 5), (2, 2), (7999, 1), (3, 1), (1, 2), (2, 2), (2, 6), (1, 3), (1, 2), (1, 1), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (4, 1), (1, 125), (1, 2), (1, 1), (2, 2), (1, 4), (2, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (4, 5), (3, 2), (2, 1), (1, 1), (2, 3), (5, 1), (2, 4)]

def checkAll : Bool :=
  match checkBlocks blocks (toZ 479611) with
  | none => false
  | some zf => zf % 2 ^ (2 ^ 13) == 0

lemma checkAll_eq_true : checkAll = true := by decide +kernel

lemma blocks_len : blocks.length = 389 := by decide +kernel
lemma blocks_steps : (blocks.map (fun p => p.1 + p.2)).sum = 17997 := by decide +kernel
lemma blocks_odd : (blocks.map Prod.fst).sum = 16930 := by decide +kernel

lemma apply_S0257 (hS : Collatz.S.S0257) (n k : ℕ) :
    2 ^ oddCount CL5 n k ≤ (n + 1) ^ (3 * (switches n k + 1)) :=
  hS n k

lemma checkAll_extract (h : checkAll = true) :
    ∃ zf, checkBlocks blocks (toZ 479611) = some zf ∧ zf % 2 ^ (2 ^ 13) = 0 := by
  unfold checkAll at h
  generalize checkBlocks blocks (toZ 479611) = r at h ⊢
  cases r with
  | none => simp at h
  | some zf => exact ⟨zf, rfl, beq_iff_eq.mp h⟩

lemma arith_contra (s : ℕ) (hs : s ≤ 389) :
    ¬ (2 ^ 25122 ≤ (479611 + 1) ^ (3 * (s + 1))) := by
  have hlt : (479611 + 1) ^ (3 * (s + 1)) < 2 ^ 25122 := by
    have hbase : (479612 : ℕ) < 2 ^ 19 := by norm_num
    calc
      (479611 + 1) ^ (3 * (s + 1))
          ≤ (479612 : ℕ) ^ 1170 := by
            apply Nat.pow_le_pow_right (by omega)
            omega
      _ < (2 ^ 19) ^ 1170 := Nat.pow_lt_pow_left hbase (by omega)
      _ = 2 ^ (19 * 1170) := (pow_mul 2 19 1170).symm
      _ < 2 ^ 25122 := Nat.pow_lt_pow_right (by omega) (by omega)
  exact Nat.not_le.mpr hlt

theorem main : ¬ Collatz.S.S0257 := by
  intro hS
  obtain ⟨zf, hcb, hchk⟩ := checkAll_extract checkAll_eq_true
  obtain ⟨hzf, hodd1, hsw1⟩ := checkBlocks_spec blocks 479611 zf hcb
  rw [blocks_steps] at hzf hodd1 hsw1
  rw [blocks_odd] at hodd1
  rw [blocks_len] at hsw1
  rw [← hzf] at hchk
  obtain ⟨_, hodd2, hsw2⟩ := oddPow_step 13 (CL5^[17997] 479611) hchk
  have hodd_tot : oddCount CL5 479611 (17997 + 2 ^ 13) = 25122 := by
    rw [oddCount_add, hodd1, hodd2]; norm_num
  have hsw_tot : switches 479611 (17997 + 2 ^ 13) ≤ 389 := by
    have hsw_add := switches_add 479611 17997 (2 ^ 13)
    omega
  have hbound := apply_S0257 hS 479611 (17997 + 2 ^ 13)
  rw [hodd_tot] at hbound
  exact arith_contra (switches 479611 (17997 + 2 ^ 13)) hsw_tot hbound

end Collatz.P.S0257NotAux

theorem Collatz.P.S0257_not : ¬ Collatz.S.S0257 := Collatz.P.S0257NotAux.main

