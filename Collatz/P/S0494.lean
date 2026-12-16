import Collatz.S.S0494
import Collatz.P.S0334

noncomputable section

namespace Collatz.P.S0494Aux

open Collatz Finset BigOperators Real Function Collatz.P.S0334Reduction
open scoped Matrix

/-! ### Part 1: Collatz affine word formulas -/

def wordOdd (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => wordOdd w k + if w k then 1 else 0

def wordNum (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if w k then 3 * wordNum w k + 2 ^ k else wordNum w k

lemma wordOdd_le (w : ℕ → Bool) : ∀ k, wordOdd w k ≤ k
  | 0 => le_rfl
  | k + 1 => by
    unfold wordOdd
    have := wordOdd_le w k
    split_ifs <;> omega

lemma wordNum_le (w : ℕ → Bool) : ∀ k, wordNum w k ≤ 4 ^ k
  | 0 => by simp [wordNum]
  | k + 1 => by
    unfold wordNum
    have ih := wordNum_le w k
    have h24 : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by omega) k
    split_ifs
    · calc 3 * wordNum w k + 2 ^ k ≤ 3 * 4 ^ k + 4 ^ k := by omega
        _ = 4 ^ (k + 1) := by rw [pow_succ]; ring
    · calc wordNum w k ≤ 4 ^ k := ih
        _ ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)

lemma collatz_step_eq (y : ℕ) :
    2 * T y = if y % 2 = 1 then 3 * y + 1 else y := by
  unfold T
  rcases Nat.mod_two_eq_zero_or_one y with he | ho
  · simp only [he, ↓reduceIte, show ¬ (0 = 1) by decide]
    omega
  · simp only [ho, show ¬ (1 = 0) by decide, ↓reduceIte]
    omega

lemma collatz_word_eq (w : ℕ → Bool) (y : ℕ) :
    ∀ k, (∀ i < k, (T^[i] y % 2 = 1) ↔ w i = true) →
      2 ^ k * T^[k] y = 3 ^ wordOdd w k * y + wordNum w k
  | 0, _ => by simp [wordOdd, wordNum]
  | k + 1, hw => by
    have ih := collatz_word_eq w y k (fun i hi => hw i (by omega))
    have hstep := collatz_step_eq (T^[k] y)
    have hwk := hw k (by omega)
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc, hstep]
    unfold wordOdd wordNum
    cases h : w k
    · have he : ¬ (T^[k] y % 2 = 1) := by intro h1; have := hwk.mp h1; simp [h] at this
      simp only [he, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih
    · have ho : T^[k] y % 2 = 1 := hwk.mpr h
      simp only [ho, ↓reduceIte, pow_succ']
      calc
        2 ^ k * (3 * T^[k] y + 1) = 3 * (2 ^ k * T^[k] y) + 2 ^ k := by ring
        _ = 3 * (3 ^ wordOdd w k * y + wordNum w k) + 2 ^ k := by rw [ih]
        _ = 3 * 3 ^ wordOdd w k * y + (3 * wordNum w k + 2 ^ k) := by ring

lemma D_ne_zero {p a : ℕ} (hp : 1 ≤ p) : ((2 : ℤ) ^ p - (3 : ℤ) ^ a) ≠ 0 := by
  intro h
  have h1 : (2 : ℤ) ^ p = (3 : ℤ) ^ a := sub_eq_zero.mp h
  have h2 : (2 : ℕ) ^ p = 3 ^ a := by exact_mod_cast h1
  have hdvd : 2 ∣ 3 ^ a := by
    rw [← h2]
    exact dvd_pow_self 2 (by omega)
  have h23 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd
  omega

lemma periodic_step_int (w : ℕ → Bool) (p y : ℕ)
    (hw : ∀ i < p, (T^[i] y % 2 = 1) ↔ w i = true) :
    (2 : ℤ) ^ p * (((2 : ℤ) ^ p - (3 : ℤ) ^ wordOdd w p) * (T^[p] y : ℤ) - (wordNum w p : ℤ)) =
      (3 : ℤ) ^ wordOdd w p * (((2 : ℤ) ^ p - (3 : ℤ) ^ wordOdd w p) * (y : ℤ) - (wordNum w p : ℤ)) := by
  have heq : (2 : ℤ) ^ p * (T^[p] y : ℤ) = (3 : ℤ) ^ wordOdd w p * (y : ℤ) + (wordNum w p : ℤ) := by
    exact_mod_cast collatz_word_eq w y p hw
  set D : ℤ := (2 : ℤ) ^ p - (3 : ℤ) ^ wordOdd w p
  calc
    (2 : ℤ) ^ p * (D * (T^[p] y : ℤ) - (wordNum w p : ℤ))
        = D * ((2 : ℤ) ^ p * (T^[p] y : ℤ)) - (2 : ℤ) ^ p * (wordNum w p : ℤ) := by ring
    _ = D * ((3 : ℤ) ^ wordOdd w p * (y : ℤ) + (wordNum w p : ℤ)) - (2 : ℤ) ^ p * (wordNum w p : ℤ) := by
          rw [heq]
    _ = (3 : ℤ) ^ wordOdd w p * (D * (y : ℤ) - (wordNum w p : ℤ)) := by
          dsimp only [D]; ring

lemma periodic_block_int (w : ℕ → Bool) (p z : ℕ) :
    ∀ q, (∀ m < q, ∀ i < p, (T^[m * p + i] z % 2 = 1) ↔ w i = true) →
      (2 : ℤ) ^ (q * p) *
          (((2 : ℤ) ^ p - (3 : ℤ) ^ wordOdd w p) * (T^[q * p] z : ℤ) - (wordNum w p : ℤ)) =
        (3 : ℤ) ^ (q * wordOdd w p) *
          (((2 : ℤ) ^ p - (3 : ℤ) ^ wordOdd w p) * (z : ℤ) - (wordNum w p : ℤ))
  | 0, _ => by simp
  | q + 1, hw => by
    have ih := periodic_block_int w p z q (fun m hm i hi => hw m (by omega) i hi)
    have hstep := periodic_step_int w p (T^[q * p] z) (fun i hi => by
      rw [← Function.iterate_add_apply, add_comm]
      exact hw q (by omega) i hi)
    have hiter : T^[(q + 1) * p] z = T^[p] (T^[q * p] z) := by
      rw [← Function.iterate_add_apply, Nat.succ_mul, add_comm]
    rw [hiter, Nat.succ_mul, pow_add, mul_assoc, hstep, ← mul_assoc, mul_comm ((2 : ℤ) ^ (q * p)),
      mul_assoc, ih, ← mul_assoc, ← pow_add, add_comm (wordOdd w p), ← Nat.succ_mul]

lemma fixed_point_of_U_zero (w : ℕ → Bool) (p z : ℕ)
    (hw : ∀ i < p, (T^[i] z % 2 = 1) ↔ w i = true)
    (h0 : ((2 : ℤ) ^ p - (3 : ℤ) ^ wordOdd w p) * (z : ℤ) - (wordNum w p : ℤ) = 0) :
    T^[p] z = z := by
  have heq : (2 : ℤ) ^ p * (T^[p] z : ℤ) = (3 : ℤ) ^ wordOdd w p * (z : ℤ) + (wordNum w p : ℤ) := by
    exact_mod_cast collatz_word_eq w z p hw
  have hS : (wordNum w p : ℤ) = ((2 : ℤ) ^ p - (3 : ℤ) ^ wordOdd w p) * (z : ℤ) := by linarith
  rw [hS] at heq
  have heq' : (2 : ℤ) ^ p * (T^[p] z : ℤ) = (2 : ℤ) ^ p * (z : ℤ) := by linarith
  have h2p : (2 : ℤ) ^ p ≠ 0 := by positivity
  have hz : (T^[p] z : ℤ) = (z : ℤ) := mul_left_cancel₀ h2p heq'
  exact_mod_cast hz

/-! ### Part 2: Gapped periodic blocks and block deletion -/

structure GappedBlocks (L G B x N : ℕ) where
  s : ℕ → ℕ
  e : ℕ → ℕ
  p : ℕ → ℕ
  hs0 : s 0 ≤ G
  hse : ∀ j < B, s j ≤ e j
  hp : ∀ j < B, 1 ≤ p j ∧ p j ≤ L
  hper : ∀ j < B, ∀ i, s j ≤ i → i + p j < e j → T^[i] x % 2 = T^[i + p j] x % 2
  hgap : ∀ j, j + 1 < B → e j ≤ s (j + 1) ∧ s (j + 1) - e j ≤ G
  hend0 : B = 0 → N ≤ G
  hend : 0 < B → e (B - 1) ≤ N ∧ N - e (B - 1) ≤ G

lemma GappedBlocks.e_le_N {L G B x N : ℕ} (gb : GappedBlocks L G B x N) :
    ∀ j < B, gb.e j ≤ N := by
  intro j hj
  have hmono : ∀ d, j + d < B → gb.e j ≤ gb.e (j + d) := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hlt
      have h1 := ih (by omega)
      have h2 := (gb.hgap (j + d) (by omega)).1
      have h3 := gb.hse (j + d + 1) (by omega)
      rw [← add_assoc]
      omega
  have hlast := hmono (B - 1 - j) (by omega)
  rw [show j + (B - 1 - j) = B - 1 by omega] at hlast
  exact hlast.trans (gb.hend (by omega)).1

-- Clean version of delete that handles B = 0 without needing gb.s 1
def GappedBlocks.deleteClean {L G B x N M : ℕ} (gb : GappedBlocks L G (B + 1) x N)
    (j0 : ℕ) (hj0 : j0 < B + 1) (hshort : gb.e j0 - gb.s j0 ≤ M) :
    GappedBlocks L (2 * G + M) B x N :=
  if hB0 : B = 0 then
    { s := fun _ => 0
      e := fun _ => 0
      p := fun _ => 1
      hs0 := Nat.zero_le _
      hse := fun _ hj => by omega
      hp := fun _ hj => by omega
      hper := fun _ hj => by omega
      hgap := fun _ hj => by omega
      hend0 := fun _ => by
        subst hB0
        have hj00 : j0 = 0 := by omega
        subst hj00
        have h1 := gb.hs0
        have h2 := gb.hse 0 (by omega)
        have h3 := gb.hend (by omega)
        simp only [Nat.add_sub_cancel] at h3
        omega
      hend := fun h => by omega }
  else
    { s := fun j => if j < j0 then gb.s j else gb.s (j + 1)
      e := fun j => if j < j0 then gb.e j else gb.e (j + 1)
      p := fun j => if j < j0 then gb.p j else gb.p (j + 1)
      hs0 := by
        split_ifs with h0
        · exact gb.hs0.trans (by omega)
        · have hj00 : j0 = 0 := by omega
          subst hj00
          have h1 := gb.hs0
          have h2 := gb.hse 0 (by omega)
          have h3 := gb.hgap 0 (by omega)
          omega
      hse := fun j hj => by split_ifs <;> exact gb.hse _ (by omega)
      hp := fun j hj => by split_ifs <;> exact gb.hp _ (by omega)
      hper := fun j hj => by split_ifs <;> exact gb.hper _ (by omega)
      hgap := fun j hj => by
        by_cases h1 : j + 1 < j0
        · simp only [show j < j0 by omega, h1, ↓reduceIte]
          have hg := gb.hgap j (by omega)
          exact ⟨hg.1, hg.2.trans (by omega)⟩
        · by_cases h2 : j < j0
          · have heq : j + 1 = j0 := by omega
            simp only [h2, h1, ↓reduceIte]
            have hg1 := gb.hgap j (by omega)
            have hg2 := gb.hgap j0 (by omega)
            have hsj0 := gb.hse j0 (by omega)
            rw [heq] at hg1 ⊢
            omega
          · simp only [h2, h1, ↓reduceIte]
            have hg := gb.hgap (j + 1) (by omega)
            exact ⟨hg.1, hg.2.trans (by omega)⟩
      hend0 := fun h => absurd h hB0
      hend := fun _ => by
        by_cases hlast : B - 1 < j0
        · have hj0B : j0 = B := by omega
          simp only [hlast, ↓reduceIte]
          have hg := gb.hgap (B - 1) (by omega)
          have hsB := gb.hse B (by omega)
          have hendB := gb.hend (by omega)
          simp only [Nat.add_sub_cancel, show B - 1 + 1 = B by omega] at hg hendB
          rw [hj0B] at hshort
          omega
        · simp only [hlast, ↓reduceIte]
          have hendB := gb.hend (by omega)
          simp only [Nat.add_sub_cancel, show B - 1 + 1 = B by omega] at hendB ⊢
          exact ⟨hendB.1, hendB.2.trans (by omega)⟩ }

/-! ### Part 3: Finite configuration space and unrolled Collatz identity -/

structure Cfg (L G B : ℕ) where
  p : Fin B → Fin (L + 1)
  v : Fin B → Fin L → Bool
  g : Fin B → Fin (L + G + 1)
  u : Fin B → Fin (L + G) → Bool
  deriving DecidableEq

instance (L G B : ℕ) : Fintype (Cfg L G B) :=
  Fintype.ofEquiv
    ((Fin B → Fin (L + 1)) × (Fin B → Fin L → Bool) ×
      (Fin B → Fin (L + G + 1)) × (Fin B → Fin (L + G) → Bool))
    { toFun := fun ⟨p, v, g, u⟩ => ⟨p, v, g, u⟩
      invFun := fun c => ⟨c.p, c.v, c.g, c.u⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

def extBool {M : ℕ} (f : Fin M → Bool) (i : ℕ) : Bool :=
  if h : i < M then f ⟨i, h⟩ else false

def cfgP {L G B : ℕ} (c : Cfg L G B) (j : Fin B) : ℕ := (c.p j).1
def cfgA {L G B : ℕ} (c : Cfg L G B) (j : Fin B) : ℕ := wordOdd (extBool (c.v j)) (cfgP c j)
def cfgS {L G B : ℕ} (c : Cfg L G B) (j : Fin B) : ℕ := wordNum (extBool (c.v j)) (cfgP c j)
def cfgD {L G B : ℕ} (c : Cfg L G B) (j : Fin B) : ℤ := (2 : ℤ) ^ cfgP c j - (3 : ℤ) ^ cfgA c j
def cfgG {L G B : ℕ} (c : Cfg L G B) (j : Fin B) : ℕ := (c.g j).1
def cfgR {L G B : ℕ} (c : Cfg L G B) (j : Fin B) : ℕ := wordOdd (extBool (c.u j)) (cfgG c j)
def cfgC {L G B : ℕ} (c : Cfg L G B) (j : Fin B) : ℕ := wordNum (extBool (c.u j)) (cfgG c j)

def cfgDelta {L G B : ℕ} (c : Cfg L G B) (j : ℕ) (hj : j + 1 < B) : ℤ :=
  let j0 : Fin B := ⟨j, by omega⟩
  let j1 : Fin B := ⟨j + 1, hj⟩
  (3 : ℤ) ^ cfgR c j0 * cfgD c j1 * (cfgS c j0 : ℤ) +
    cfgD c j0 * cfgD c j1 * (cfgC c j0 : ℤ) -
    (2 : ℤ) ^ cfgG c j0 * cfgD c j0 * (cfgS c j1 : ℤ)

def cfgPrefixD {L G B : ℕ} (c : Cfg L G B) (j : ℕ) : ℤ :=
  ∏ i ∈ (Finset.univ : Finset (Fin B)).filter (fun i => i.1 < j), cfgD c i

def cfgSuffixD {L G B : ℕ} (c : Cfg L G B) (j : ℕ) : ℤ :=
  ∏ i ∈ (Finset.univ : Finset (Fin B)).filter (fun i => j < i.1), cfgD c i

def cfgSuffixR {L G B : ℕ} (c : Cfg L G B) (j : ℕ) : ℕ :=
  ∑ i ∈ (Finset.univ : Finset (Fin B)).filter (fun i => j ≤ i.1 ∧ i.1 + 1 < B), cfgR c i

def cfgAlpha {L G B : ℕ} (c : Cfg L G B) (m : Fin B) : ℤ :=
  if h0 : m.1 = 0 then
    (3 : ℤ) ^ cfgSuffixR c 0 * cfgSuffixD c 0
  else
    cfgPrefixD c (m.1 - 1) * cfgDelta c (m.1 - 1) (by omega) *
      (3 : ℤ) ^ cfgSuffixR c m.1 * cfgSuffixD c m.1

lemma cfgAlpha_zero_ne {L G B : ℕ} (c : Cfg L G (B + 1))
    (hp : ∀ j : Fin (B + 1), 1 ≤ cfgP c j) :
    cfgAlpha c ⟨0, Nat.zero_lt_succ B⟩ ≠ 0 := by
  unfold cfgAlpha cfgSuffixD
  simp only [↓reduceDIte]
  refine mul_ne_zero (by positivity) ?_
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => D_ne_zero (hp i))

/-! ### Part 4: Unrolling the linear recurrence across B blocks -/

lemma unroll_blocks {L G B : ℕ} (c : Cfg L G B) (q : Fin B → ℕ)
    (U : Fin B → ℤ) (U0 : ℤ)
    (h0 : ∀ hB : 0 < B, (2 : ℤ) ^ (q ⟨0, hB⟩ * cfgP c ⟨0, hB⟩) * U ⟨0, hB⟩ =
      (3 : ℤ) ^ (q ⟨0, hB⟩ * cfgA c ⟨0, hB⟩) * U0)
    (hrec : ∀ j (hj : j + 1 < B),
      let j0 : Fin B := ⟨j, by omega⟩
      let j1 : Fin B := ⟨j + 1, hj⟩
      (2 : ℤ) ^ (q j1 * cfgP c j1 + cfgG c j0) * cfgD c j0 * U j1 =
        (3 : ℤ) ^ (q j1 * cfgA c j1 + cfgR c j0) * cfgD c j1 * U j0 +
          (3 : ℤ) ^ (q j1 * cfgA c j1) * cfgDelta c j hj) :
    ∀ j (hj : j < B),
      let N_of := fun t => ∑ i ∈ (Finset.univ : Finset (Fin B)).filter (fun i => i.1 ≤ t), q i * cfgP c i
      let K_of := fun t => ∑ i ∈ (Finset.univ : Finset (Fin B)).filter (fun i => i.1 ≤ t), q i * cfgA c i
      let G_of := fun t => ∑ i ∈ (Finset.univ : Finset (Fin B)).filter (fun i => i.1 < t), cfgG c i
      let R_of := fun a b => ∑ i ∈ (Finset.univ : Finset (Fin B)).filter (fun i => a ≤ i.1 ∧ i.1 < b), cfgR c i
      let D_between := fun a b => ∏ i ∈ (Finset.univ : Finset (Fin B)).filter (fun i => a < i.1 ∧ i.1 ≤ b), cfgD c i
      (2 : ℤ) ^ (N_of j + G_of j) * cfgPrefixD c j * U ⟨j, hj⟩ =
        (3 : ℤ) ^ R_of 0 j * D_between 0 j * U0 * (3 : ℤ) ^ K_of j +
        ∑ m ∈ (Finset.univ : Finset (Fin B)).filter (fun i => 1 ≤ i.1 ∧ i.1 ≤ j),
          cfgPrefixD c (m.1 - 1) * (if hm1 : 1 ≤ m.1 then cfgDelta c (m.1 - 1) (by omega) else 0) *
            (3 : ℤ) ^ R_of m.1 j * D_between m.1 j *
            (2 : ℤ) ^ (N_of (m.1 - 1) + G_of (m.1 - 1)) * (3 : ℤ) ^ (K_of j - K_of (m.1 - 1)) := by
  intro j
  induction j with
  | zero =>
    intro hj
    have hN0 : ∑ i ∈ (Finset.univ : Finset (Fin B)).filter (fun i => i.1 ≤ 0), q i * cfgP c i =
        q ⟨0, hj⟩ * cfgP c ⟨0, hj⟩ := by
      have hfil : (Finset.univ : Finset (Fin B)).filter (fun i => i.1 ≤ 0) = {⟨0, hj⟩} := by
        ext i; simp [Fin.ext_iff]
      rw [hfil, Finset.sum_singleton]
    have hK0 : ∑ i ∈ (Finset.univ : Finset (Fin B)).filter (fun i => i.1 ≤ 0), q i * cfgA c i =
        q ⟨0, hj⟩ * cfgA c ⟨0, hj⟩ := by
      have hfil : (Finset.univ : Finset (Fin B)).filter (fun i => i.1 ≤ 0) = {⟨0, hj⟩} := by
        ext i; simp [Fin.ext_iff]
      rw [hfil, Finset.sum_singleton]
    have hG0 : ∑ i ∈ (Finset.univ : Finset (Fin B)).filter (fun i => i.1 < 0), cfgG c i = 0 := by
      simp
    have hR0 : ∑ i ∈ (Finset.univ : Finset (Fin B)).filter (fun i => 0 ≤ i.1 ∧ i.1 < 0), cfgR c i = 0 := by
      simp
    have hP0 : cfgPrefixD c 0 = 1 := by unfold cfgPrefixD; simp
    have hDb0 : ∏ i ∈ (Finset.univ : Finset (Fin B)).filter (fun i => 0 < i.1 ∧ i.1 ≤ 0), cfgD c i = 1 := by
      have : (Finset.univ : Finset (Fin B)).filter (fun i => 0 < i.1 ∧ i.1 ≤ 0) = ∅ := by
        ext i; simp; omega
      rw [this, Finset.prod_empty]
    have hSum0 : (Finset.univ : Finset (Fin B)).filter (fun i => 1 ≤ i.1 ∧ i.1 ≤ 0) = ∅ := by
      ext i; simp; omega
    simp only [hN0, hK0, hG0, hR0, hP0, hDb0, hSum0, add_zero, mul_one, pow_zero, one_mul,
      Finset.sum_empty]
    rw [h0 hj]; ring
  | succ j ih =>
    intro hj
    have hj' : j < B := by omega
    have ih' := ih hj'
    let j0 : Fin B := ⟨j, hj'⟩
    let j1 : Fin B := ⟨j + 1, hj⟩
    set N_of := fun t => ∑ i ∈ (Finset.univ : Finset (Fin B)).filter (fun i => i.1 ≤ t), q i * cfgP c i
    set K_of := fun t => ∑ i ∈ (Finset.univ : Finset (Fin B)).filter (fun i => i.1 ≤ t), q i * cfgA c i
    set G_of := fun t => ∑ i ∈ (Finset.univ : Finset (Fin B)).filter (fun i => i.1 < t), cfgG c i
    set R_of := fun a b => ∑ i ∈ (Finset.univ : Finset (Fin B)).filter (fun i => a ≤ i.1 ∧ i.1 < b), cfgR c i
    set D_between := fun a b => ∏ i ∈ (Finset.univ : Finset (Fin B)).filter (fun i => a < i.1 ∧ i.1 ≤ b), cfgD c i
    -- Split index sets for j + 1
    have hN_step : N_of (j + 1) = N_of j + q j1 * cfgP c j1 := by
      have hfil : (Finset.univ : Finset (Fin B)).filter (fun i => i.1 ≤ j + 1) =
          insert j1 ((Finset.univ : Finset (Fin B)).filter (fun i => i.1 ≤ j)) := by
        ext i; simp [j1, Fin.ext_iff]; omega
      have hnm : j1 ∉ (Finset.univ : Finset (Fin B)).filter (fun i => i.1 ≤ j) := by simp [j1]
      dsimp only [N_of]; rw [hfil, Finset.sum_insert hnm, add_comm]
    have hK_step : K_of (j + 1) = K_of j + q j1 * cfgA c j1 := by
      have hfil : (Finset.univ : Finset (Fin B)).filter (fun i => i.1 ≤ j + 1) =
          insert j1 ((Finset.univ : Finset (Fin B)).filter (fun i => i.1 ≤ j)) := by
        ext i; simp [j1, Fin.ext_iff]; omega
      have hnm : j1 ∉ (Finset.univ : Finset (Fin B)).filter (fun i => i.1 ≤ j) := by simp [j1]
      dsimp only [K_of]; rw [hfil, Finset.sum_insert hnm, add_comm]
    have hG_step : G_of (j + 1) = G_of j + cfgG c j0 := by
      have hfil : (Finset.univ : Finset (Fin B)).filter (fun i => i.1 < j + 1) =
          insert j0 ((Finset.univ : Finset (Fin B)).filter (fun i => i.1 < j)) := by
        ext i; simp [j0, Fin.ext_iff]; omega
      have hnm : j0 ∉ (Finset.univ : Finset (Fin B)).filter (fun i => i.1 < j) := by simp [j0]
      dsimp only [G_of]; rw [hfil, Finset.sum_insert hnm, add_comm]
    have hP_step : cfgPrefixD c (j + 1) = cfgPrefixD c j * cfgD c j0 := by
      have hfil : (Finset.univ : Finset (Fin B)).filter (fun i => i.1 < j + 1) =
          insert j0 ((Finset.univ : Finset (Fin B)).filter (fun i => i.1 < j)) := by
        ext i; simp [j0, Fin.ext_iff]; omega
      have hnm : j0 ∉ (Finset.univ : Finset (Fin B)).filter (fun i => i.1 < j) := by simp [j0]
      unfold cfgPrefixD; rw [hfil, Finset.prod_insert hnm, mul_comm]
    have hR_step : ∀ a ≤ j, R_of a (j + 1) = R_of a j + cfgR c j0 := by
      intro a ha
      have hfil : (Finset.univ : Finset (Fin B)).filter (fun i => a ≤ i.1 ∧ i.1 < j + 1) =
          insert j0 ((Finset.univ : Finset (Fin B)).filter (fun i => a ≤ i.1 ∧ i.1 < j)) := by
        ext i; simp [j0, Fin.ext_iff]; omega
      have hnm : j0 ∉ (Finset.univ : Finset (Fin B)).filter (fun i => a ≤ i.1 ∧ i.1 < j) := by
        simp [j0]
      dsimp only [R_of]; rw [hfil, Finset.sum_insert hnm, add_comm]
    have hDb_step : ∀ a ≤ j, D_between a (j + 1) = D_between a j * cfgD c j1 := by
      intro a ha
      have hfil : (Finset.univ : Finset (Fin B)).filter (fun i => a < i.1 ∧ i.1 ≤ j + 1) =
          insert j1 ((Finset.univ : Finset (Fin B)).filter (fun i => a < i.1 ∧ i.1 ≤ j)) := by
        ext i; simp [j1, Fin.ext_iff]; omega
      have hnm : j1 ∉ (Finset.univ : Finset (Fin B)).filter (fun i => a < i.1 ∧ i.1 ≤ j) := by
        simp [j1]
      dsimp only [D_between]; rw [hfil, Finset.prod_insert hnm, mul_comm]
    have hR_self : R_of (j + 1) (j + 1) = 0 := by
      dsimp only [R_of]
      have : (Finset.univ : Finset (Fin B)).filter (fun i => j + 1 ≤ i.1 ∧ i.1 < j + 1) = ∅ := by
        ext i; simp
      rw [this, Finset.sum_empty]
    have hDb_self : D_between (j + 1) (j + 1) = 1 := by
      dsimp only [D_between]
      have : (Finset.univ : Finset (Fin B)).filter (fun i => j + 1 < i.1 ∧ i.1 ≤ j + 1) = ∅ := by
        ext i; simp
      rw [this, Finset.prod_empty]
    have hK_mono : ∀ a ≤ j, K_of a ≤ K_of j := by
      intro a ha
      dsimp only [K_of]
      exact Finset.sum_le_sum_of_subset (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
    -- Apply recurrence
    have hr := hrec j hj
    have hLHS : (2 : ℤ) ^ (N_of (j + 1) + G_of (j + 1)) * cfgPrefixD c (j + 1) * U j1 =
        ((3 : ℤ) ^ (q j1 * cfgA c j1 + cfgR c j0) * cfgD c j1) *
          ((2 : ℤ) ^ (N_of j + G_of j) * cfgPrefixD c j * U j0) +
        cfgPrefixD c j * cfgDelta c j hj * (2 : ℤ) ^ (N_of j + G_of j) *
          (3 : ℤ) ^ (q j1 * cfgA c j1) := by
      calc
        (2 : ℤ) ^ (N_of (j + 1) + G_of (j + 1)) * cfgPrefixD c (j + 1) * U j1
            = (2 : ℤ) ^ (N_of j + G_of j) * cfgPrefixD c j *
                ((2 : ℤ) ^ (q j1 * cfgP c j1 + cfgG c j0) * cfgD c j0 * U j1) := by
              rw [hN_step, hG_step, hP_step, show N_of j + q j1 * cfgP c j1 + (G_of j + cfgG c j0) =
                (N_of j + G_of j) + (q j1 * cfgP c j1 + cfgG c j0) by omega, pow_add]; ring
        _ = (2 : ℤ) ^ (N_of j + G_of j) * cfgPrefixD c j *
              ((3 : ℤ) ^ (q j1 * cfgA c j1 + cfgR c j0) * cfgD c j1 * U j0 +
                (3 : ℤ) ^ (q j1 * cfgA c j1) * cfgDelta c j hj) := by rw [hr]
        _ = _ := by ring
    -- Split the RHS sum at j1
    have hSum_split : (Finset.univ : Finset (Fin B)).filter (fun i => 1 ≤ i.1 ∧ i.1 ≤ j + 1) =
        insert j1 ((Finset.univ : Finset (Fin B)).filter (fun i => 1 ≤ i.1 ∧ i.1 ≤ j)) := by
      ext i; simp [j1, Fin.ext_iff]; omega
    have hnm_j1 : j1 ∉ (Finset.univ : Finset (Fin B)).filter (fun i => 1 ≤ i.1 ∧ i.1 ≤ j) := by
      simp [j1]
    dsimp only; change (2 : ℤ) ^ (N_of (j + 1) + G_of (j + 1)) * cfgPrefixD c (j + 1) * U j1 = _
    rw [hLHS, ih', hSum_split, Finset.sum_insert hnm_j1]
    have hterm_j1 : cfgPrefixD c (j1.1 - 1) * (if hm1 : 1 ≤ j1.1 then cfgDelta c (j1.1 - 1) (by omega) else 0) *
        (3 : ℤ) ^ R_of j1.1 (j + 1) * D_between j1.1 (j + 1) *
        (2 : ℤ) ^ (N_of (j1.1 - 1) + G_of (j1.1 - 1)) * (3 : ℤ) ^ (K_of (j + 1) - K_of (j1.1 - 1)) =
        cfgPrefixD c j * cfgDelta c j hj * (2 : ℤ) ^ (N_of j + G_of j) *
          (3 : ℤ) ^ (q j1 * cfgA c j1) := by
      dsimp only [j1]
      simp only [Nat.succ_le_succ, Nat.zero_le, ↓reduceDIte, Nat.add_sub_cancel,
        hR_self, hDb_self, hK_step, Nat.add_sub_cancel_left, pow_zero, mul_one]
      ring
    rw [hterm_j1, mul_add, Finset.mul_sum]
    have h0_match : ((3 : ℤ) ^ (q j1 * cfgA c j1 + cfgR c j0) * cfgD c j1) *
        ((3 : ℤ) ^ R_of 0 j * D_between 0 j * U0 * (3 : ℤ) ^ K_of j) =
        (3 : ℤ) ^ R_of 0 (j + 1) * D_between 0 (j + 1) * U0 * (3 : ℤ) ^ K_of (j + 1) := by
      rw [hR_step 0 (Nat.zero_le j), hDb_step 0 (Nat.zero_le j), hK_step, pow_add, pow_add, pow_add]
      ring
    have hsum_match :
        ∑ m ∈ (Finset.univ : Finset (Fin B)).filter (fun i => 1 ≤ i.1 ∧ i.1 ≤ j),
          ((3 : ℤ) ^ (q j1 * cfgA c j1 + cfgR c j0) * cfgD c j1) *
            (cfgPrefixD c (m.1 - 1) * (if hm1 : 1 ≤ m.1 then cfgDelta c (m.1 - 1) (by omega) else 0) *
              (3 : ℤ) ^ R_of m.1 j * D_between m.1 j *
              (2 : ℤ) ^ (N_of (m.1 - 1) + G_of (m.1 - 1)) * (3 : ℤ) ^ (K_of j - K_of (m.1 - 1))) =
        ∑ m ∈ (Finset.univ : Finset (Fin B)).filter (fun i => 1 ≤ i.1 ∧ i.1 ≤ j),
          cfgPrefixD c (m.1 - 1) * (if hm1 : 1 ≤ m.1 then cfgDelta c (m.1 - 1) (by omega) else 0) *
            (3 : ℤ) ^ R_of m.1 (j + 1) * D_between m.1 (j + 1) *
            (2 : ℤ) ^ (N_of (m.1 - 1) + G_of (m.1 - 1)) * (3 : ℤ) ^ (K_of (j + 1) - K_of (m.1 - 1)) := by
      refine Finset.sum_congr rfl (fun m hm => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rw [hR_step m.1 hm.2, hDb_step m.1 hm.2, hK_step,
        Nat.sub_add_comm (hK_mono (m.1 - 1) (by omega)), pow_add, pow_add, pow_add]
      ring
    rw [h0_match, hsum_match]
    ring

/-! ### Part 5: 2-adic ultrametric block-shortening lemma -/

lemma exists_small_gap_of_dvd_sum {B : ℕ}
    (N_of G_of K_of : ℕ → ℕ)
    (hN_mono : ∀ i j, i ≤ j → N_of i ≤ N_of j)
    (hG_mono : ∀ i j, i ≤ j → G_of i ≤ G_of j)
    (I : Finset (Fin B)) (hI_ne : I.Nonempty)
    (hI_pos : ∀ m ∈ I, 1 ≤ m.1)
    (b : Fin B → ℤ) (hb_ne : ∀ m ∈ I, b m ≠ 0)
    (E : ℕ) (hE : ∀ m ∈ I, N_of m.1 + G_of (m.1 - 1) ≤ E)
    (hdvd : (2 : ℤ) ^ E ∣ ∑ m ∈ I, b m * (2 : ℤ) ^ (N_of (m.1 - 1) + G_of (m.1 - 1)) *
      (3 : ℤ) ^ (K_of (B - 1) - K_of (m.1 - 1))) :
    ∃ m ∈ I, N_of m.1 - N_of (m.1 - 1) ≤ (b m).natAbs := by
  obtain ⟨m0, hm0_mem, hm0_min⟩ := Finset.exists_min_image I (fun m => m.1) hI_ne
  refine ⟨m0, hm0_mem, ?_⟩
  have hm0_pos : 1 ≤ m0.1 := hI_pos m0 hm0_mem
  set target := N_of m0.1 + G_of (m0.1 - 1)
  have htarget_le_E : target ≤ E := hE m0 hm0_mem
  have hdvd_sum : (2 : ℤ) ^ target ∣ ∑ m ∈ I, b m * (2 : ℤ) ^ (N_of (m.1 - 1) + G_of (m.1 - 1)) *
      (3 : ℤ) ^ (K_of (B - 1) - K_of (m.1 - 1)) :=
    dvd_trans (pow_dvd_pow (2 : ℤ) htarget_le_E) hdvd
  have hsplit : ∑ m ∈ I, b m * (2 : ℤ) ^ (N_of (m.1 - 1) + G_of (m.1 - 1)) *
        (3 : ℤ) ^ (K_of (B - 1) - K_of (m.1 - 1)) =
      b m0 * (2 : ℤ) ^ (N_of (m0.1 - 1) + G_of (m0.1 - 1)) *
        (3 : ℤ) ^ (K_of (B - 1) - K_of (m0.1 - 1)) +
      ∑ m ∈ I.erase m0, b m * (2 : ℤ) ^ (N_of (m.1 - 1) + G_of (m.1 - 1)) *
        (3 : ℤ) ^ (K_of (B - 1) - K_of (m.1 - 1)) :=
    (Finset.add_sum_erase I _ hm0_mem).symm
  have hdvd_rest : (2 : ℤ) ^ target ∣ ∑ m ∈ I.erase m0,
      b m * (2 : ℤ) ^ (N_of (m.1 - 1) + G_of (m.1 - 1)) *
        (3 : ℤ) ^ (K_of (B - 1) - K_of (m.1 - 1)) := by
    refine Finset.dvd_sum (fun m hm => ?_)
    have hm_ne : m ≠ m0 := (Finset.mem_erase.mp hm).1
    have hm_in : m ∈ I := (Finset.mem_erase.mp hm).2
    have hm_gt : m0.1 < m.1 := by
      have hle := hm0_min m hm_in
      have hne : m.1 ≠ m0.1 := fun h => hm_ne (Fin.ext h)
      omega
    have hle1 : N_of m0.1 ≤ N_of (m.1 - 1) := hN_mono m0.1 (m.1 - 1) (by omega)
    have hle2 : G_of (m0.1 - 1) ≤ G_of (m.1 - 1) := hG_mono (m0.1 - 1) (m.1 - 1) (by omega)
    have hpow : (2 : ℤ) ^ target ∣ (2 : ℤ) ^ (N_of (m.1 - 1) + G_of (m.1 - 1)) :=
      pow_dvd_pow (2 : ℤ) (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpow _) _
  rw [hsplit] at hdvd_sum
  have hdvd_m0 : (2 : ℤ) ^ target ∣ b m0 * (2 : ℤ) ^ (N_of (m0.1 - 1) + G_of (m0.1 - 1)) *
      (3 : ℤ) ^ (K_of (B - 1) - K_of (m0.1 - 1)) :=
    (dvd_add_left hdvd_rest).mp hdvd_sum
  -- Cancel 2^(N_of (m0.1 - 1) + G_of (m0.1 - 1))
  have hle_N : N_of (m0.1 - 1) ≤ N_of m0.1 := hN_mono (m0.1 - 1) m0.1 (by omega)
  have hdiff : target = (N_of (m0.1 - 1) + G_of (m0.1 - 1)) + (N_of m0.1 - N_of (m0.1 - 1)) := by
    dsimp only [target]; omega
  rw [hdiff, pow_add] at hdvd_m0
  have hdvd_cancel : (2 : ℤ) ^ (N_of m0.1 - N_of (m0.1 - 1)) ∣
      b m0 * (3 : ℤ) ^ (K_of (B - 1) - K_of (m0.1 - 1)) := by
    obtain ⟨k, hk⟩ := hdvd_m0
    refine ⟨k, ?_⟩
    apply mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (N_of (m0.1 - 1) + G_of (m0.1 - 1)) ≠ 0)
    linarith
  have hdvd_nat : 2 ^ (N_of m0.1 - N_of (m0.1 - 1)) ∣
      (b m0).natAbs * 3 ^ (K_of (B - 1) - K_of (m0.1 - 1)) := by
    have h := Int.natAbs_dvd_natAbs.mpr hdvd_cancel
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  have hcop : Nat.Coprime (2 ^ (N_of m0.1 - N_of (m0.1 - 1)))
      (3 ^ (K_of (B - 1) - K_of (m0.1 - 1))) :=
    (by decide : Nat.Coprime 2 3).pow _ _
  have hdvd_b : 2 ^ (N_of m0.1 - N_of (m0.1 - 1)) ∣ (b m0).natAbs :=
    hcop.dvd_of_dvd_mul_right hdvd_nat
  have hpos_b : 0 < (b m0).natAbs := Int.natAbs_pos.mpr (hb_ne m0 hm0_mem)
  have hle_pow : 2 ^ (N_of m0.1 - N_of (m0.1 - 1)) ≤ (b m0).natAbs :=
    Nat.le_of_dvd hpos_b hdvd_b
  exact (Nat.le_of_lt Nat.lt_two_pow_self).trans hle_pow

/-! ### Part 6: Linear algebra helper for L2 -/

def sumFirstMatrix (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i.1 = 0 then 1 else if i = j then 1 else 0

lemma sumFirstMatrix_det (n : ℕ) [NeZero n] : (sumFirstMatrix n).det = 1 := by
  have hut : (sumFirstMatrix n).BlockTriangular id := by
    intro i j hij
    change (if i.1 = 0 then (1 : ℤ) else if i = j then 1 else 0) = 0
    have h1 : i.1 ≠ 0 := by
      have : j.1 < i.1 := hij
      omega
    have h2 : i ≠ j := ne_of_gt hij
    simp [h1, h2]
  rw [Matrix.det_of_isUpperTriangular hut]
  apply Finset.prod_eq_one
  intro i _
  dsimp only [sumFirstMatrix]
  simp

lemma sumFirstMatrix_mulVec_zero {n : ℕ} [NeZero n] (v : Fin n → ℤ) :
    (sumFirstMatrix n).mulVec v ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ = ∑ j : Fin n, v j := by
  simp [Matrix.mulVec, dotProduct, sumFirstMatrix]

lemma sumFirstMatrix_mulVec_pos {n : ℕ} [NeZero n] (v : Fin n → ℤ) (i : Fin n) (hi : i.1 ≠ 0) :
    (sumFirstMatrix n).mulVec v i = v i := by
  simp [Matrix.mulVec, dotProduct, sumFirstMatrix, hi]

/-! ### Part 7: Main induction on B -/

lemma logb_two_three_lt : Real.logb 2 3 < 2 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  norm_num

set_option maxHeartbeats 1600000 in
lemma main_induction (L : ℕ) (η : ℝ) (hη : 0 < η) :
    ∀ B G : ℕ, ∃ C : ℝ, ∀ x N : ℕ, 0 < x →
      (∀ i j, i < j → j < N → T^[i] x ≠ T^[j] x) →
      Nonempty (GappedBlocks L G B x N) →
      (N : ℝ) ≤ (1 + η) * Real.logb 2 ((x : ℝ) + 1) + C := by
  intro B
  induction B with
  | zero =>
    intro G
    refine ⟨(G : ℝ), fun x N hx _ ⟨gb⟩ => ?_⟩
    have hN : N ≤ G := gb.hend0 rfl
    have hlog : 0 ≤ Real.logb 2 ((x : ℝ) + 1) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ x + 1))
    have : (N : ℝ) ≤ (G : ℝ) := by exact_mod_cast hN
    nlinarith
  | succ B ihB =>
    intro G
    -- First prove: for each fixed cfg : Cfg L G (B + 1), there is a constant C_cfg
    have hcfg : ∀ c : Cfg L G (B + 1), ∃ C : ℝ, ∀ x N : ℕ, 0 < x →
        (∀ i j, i < j → j < N → T^[i] x ≠ T^[j] x) →
        ∀ gb : GappedBlocks L G (B + 1) x N,
          (∀ j : Fin (B + 1), cfgP c j = gb.p j.1) →
          (∀ j : Fin (B + 1), ∀ i < gb.p j.1, (T^[gb.s j.1 + i] x % 2 = 1) ↔ extBool (c.v j) i = true) →
          (∀ j (hj : j + 1 < B + 1),
            let j0 : Fin (B + 1) := ⟨j, by omega⟩
            let qj := (gb.e j - gb.s j) / gb.p j
            cfgG c j0 = gb.s (j + 1) - (gb.s j + qj * gb.p j) ∧
            ∀ i < cfgG c j0, (T^[gb.s j + qj * gb.p j + i] x % 2 = 1) ↔ extBool (c.u j0) i = true) →
          (N : ℝ) ≤ (1 + η) * Real.logb 2 ((x : ℝ) + 1) + C := by
      intro c
      classical
      by_cases hvalid : ∀ j : Fin (B + 1), 1 ≤ cfgP c j
      · -- Active indices S = {m : Fin (B + 1) | m.1 = 0 ∨ cfgAlpha c m ≠ 0}
        set S : Finset (Fin (B + 1)) := Finset.univ.filter (fun m => m.1 = 0 ∨ cfgAlpha c m ≠ 0)
        have h0S : (⟨0, Nat.zero_lt_succ B⟩ : Fin (B + 1)) ∈ S := by simp [S]
        have hα0_ne : cfgAlpha c ⟨0, Nat.zero_lt_succ B⟩ ≠ 0 := cfgAlpha_zero_ne c hvalid
        -- Bound from deleting any block of length ≤ M_short
        -- Choose ε > 0 small enough: ε = min (η / 8) (1 / 4)
        let ε : ℝ := min (η / 8) (1 / 4)
        have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
        have hε_le_quarter : ε ≤ 1 / 4 := min_le_right _ _
        have hε_le_eta : ε ≤ η / 8 := min_le_left _ _
        have hdenom_pos : 0 < 1 - ε * Real.logb 2 3 := by
          have hlt := logb_two_three_lt
          nlinarith
        have hratio_le : (1 + ε) / (1 - ε * Real.logb 2 3) ≤ 1 + η := by
          rw [div_le_iff₀ hdenom_pos]
          have hlt := logb_two_three_lt
          have hlog_pos : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
          have h1 : ε * Real.logb 2 3 ≤ 2 * ε := by nlinarith
          have h2 : η * (ε * Real.logb 2 3) ≤ η * (2 * ε) := by nlinarith
          have h3 : η * (2 * ε) ≤ η / 2 := by nlinarith
          nlinarith
        -- Case split on S.card ≥ 2 vs S.card = 1
        by_cases hScard : 2 ≤ S.card
        · -- Subspace theorem case
          have : NeZero S.card := ⟨by omega⟩
          -- Build bijection e : Fin S.card ≃ S with e 0 = ⟨0, ...⟩
          have hS_equiv : ∃ e : Fin S.card ≃ S, (e ⟨0, by omega⟩).1 = ⟨0, Nat.zero_lt_succ B⟩ := by
            let e0 : Fin S.card ≃ S := S.equivFin.symm
            let i0 : Fin S.card := e0.symm ⟨⟨0, Nat.zero_lt_succ B⟩, h0S⟩
            let sw := Equiv.swap (⟨0, by omega⟩ : Fin S.card) i0
            refine ⟨sw.trans e0, ?_⟩
            simp [sw, i0]
          obtain ⟨e, he0⟩ := hS_equiv
          have hPST := S0334EndToEnd.padic_subspace_theorem_proved S.card hScard
            1 (sumFirstMatrix S.card) 1
            (by simp) (by rw [sumFirstMatrix_det]; decide) (by simp)
            ε hε_pos
          obtain ⟨H, hH_ne, hH_hit⟩ := hPST
          -- Max short block length from H and 2 * L
          let M_H : ℕ := H.sup (fun a =>
            Finset.univ.sup (fun i : Fin S.card =>
              ((a ⟨0, by omega⟩ - a i) * cfgAlpha c (e i).1).natAbs +
              (a i * cfgAlpha c (e i).1).natAbs))
          let M_short : ℕ := max (2 * L) (M_H + L)
          obtain ⟨C_ih, hC_ih⟩ := ihB (2 * G + M_short)
          -- Constants for the non-hyperplane bound
          let D0_abs : ℕ := (cfgD c ⟨0, Nat.zero_lt_succ B⟩).natAbs
          let S0_val : ℕ := cfgS c ⟨0, Nat.zero_lt_succ B⟩
          let C_z : ℕ := (D0_abs * (4 ^ G + 1) + S0_val) + 1
          let C_α : ℕ := (Finset.univ.sup (fun m : Fin (B + 1) => (cfgAlpha c m).natAbs)) + 1
          let C_G : ℕ := (B + 1) * (L + G)
          let C_H_val : ℝ := (C_α : ℝ) * (C_z : ℝ) * (2 : ℝ) ^ C_G
          let C_prod_val : ℝ := ((C_α : ℝ) ^ S.card) * (C_z : ℝ)
          let C_sub : ℝ := (Real.logb 2 (C_prod_val * C_H_val ^ ε + 1)) / (1 - ε * Real.logb 2 3) +
            ((B + 2) * (L + G) : ℝ)
          refine ⟨max C_ih C_sub, fun x N hx hdist gb hp_eq hv_eq hu_eq => ?_⟩
          -- Define q j = (e j - s j) / p j
          let q : Fin (B + 1) → ℕ := fun j => (gb.e j.1 - gb.s j.1) / gb.p j.1
          -- Check if any block has length ≤ M_short
          by_cases hshort_any : ∃ j : Fin (B + 1), gb.e j.1 - gb.s j.1 ≤ M_short
          · obtain ⟨j0, hj0⟩ := hshort_any
            have hle := hC_ih x N hx hdist ⟨gb.deleteClean j0.1 j0.2 hj0⟩
            exact hle.trans (by linarith [le_max_left C_ih C_sub])
          · push Not at hshort_any
            -- Every block has length > M_short ≥ 2 * L, so q j ≥ 2 for all j
            have hq_ge2 : ∀ j : Fin (B + 1), 2 ≤ q j := by
              intro j
              have hlen : M_short < gb.e j.1 - gb.s j.1 := hshort_any j
              have hpj := gb.hp j.1 j.2
              dsimp only [q]
              have h2L : 2 * gb.p j.1 ≤ gb.e j.1 - gb.s j.1 := by
                have : 2 * L ≤ M_short := le_max_left _ _
                omega
              exact (Nat.le_div_iff_mul_le (by omega)).mpr h2L
            -- Define z_j, w_j, U_j, U0
            let z : Fin (B + 1) → ℕ := fun j => T^[gb.s j.1] x
            let w : Fin (B + 1) → ℕ := fun j => T^[gb.s j.1 + q j * gb.p j.1] x
            let U : Fin (B + 1) → ℤ := fun j => cfgD c j * (w j : ℤ) - (cfgS c j : ℤ)
            let U0 : ℤ := cfgD c ⟨0, Nat.zero_lt_succ B⟩ * (z ⟨0, Nat.zero_lt_succ B⟩ : ℤ) -
              (cfgS c ⟨0, Nat.zero_lt_succ B⟩ : ℤ)
            -- Show periodic word holds for each period in block j
            have hblock_per : ∀ j : Fin (B + 1), ∀ m < q j, ∀ i < cfgP c j,
                (T^[m * cfgP c j + i] (z j) % 2 = 1) ↔ extBool (c.v j) i = true := by
              intro j m hm i hi
              rw [hp_eq j] at hi ⊢
              dsimp only [z]
              rw [← Function.iterate_add_apply, add_comm (m * gb.p j.1 + i)]
              -- By periodicity, T^[s j + m * p j + i] x % 2 = T^[s j + i] x % 2
              have hper_m : ∀ k ≤ m, T^[gb.s j.1 + k * gb.p j.1 + i] x % 2 =
                  T^[gb.s j.1 + i] x % 2 := by
                intro k
                induction k with
                | zero => intro _; simp
                | succ k ihk =>
                  intro hk
                  have hlt_e : gb.s j.1 + k * gb.p j.1 + i + gb.p j.1 < gb.e j.1 := by
                    have hq_mul : q j * gb.p j.1 ≤ gb.e j.1 - gb.s j.1 :=
                      Nat.div_mul_le_self _ _
                    have hk1 : (k + 1) * gb.p j.1 + i < q j * gb.p j.1 := by
                      calc (k + 1) * gb.p j.1 + i < (k + 1) * gb.p j.1 + gb.p j.1 := by omega
                        _ = (k + 2) * gb.p j.1 := by ring
                        _ ≤ q j * gb.p j.1 := by
                          -- wait k < m < q j so k + 1 ≤ m < q j, wait k + 1 ≤ q j - 1 -> k + 2 ≤ q j? No!
                          -- k + 1 ≤ m ≤ q j - 1, so k + 1 < q j, so k + 2 ≤ q j!
                          exact Nat.mul_le_mul_right _ (by omega)
                    have hse := gb.hse j.1 j.2
                    calc gb.s j.1 + k * gb.p j.1 + i + gb.p j.1
                        = gb.s j.1 + ((k + 1) * gb.p j.1 + i) := by ring
                      _ < gb.s j.1 + q j * gb.p j.1 := by omega
                      _ ≤ gb.e j.1 := by omega
                  have hstep := gb.hper j.1 j.2 (gb.s j.1 + k * gb.p j.1 + i) (by omega) hlt_e
                  rw [← ihk (by omega), show gb.s j.1 + (k + 1) * gb.p j.1 + i =
                    gb.s j.1 + k * gb.p j.1 + i + gb.p j.1 by ring]
                  exact hstep.symm
              rw [show gb.s j.1 + (m * gb.p j.1 + i) = gb.s j.1 + m * gb.p j.1 + i by omega,
                hper_m m le_rfl]
              exact hv_eq j i hi
            -- Verify h0 and hrec for unroll_blocks
            have h0_blk : ∀ hB : 0 < B + 1,
                (2 : ℤ) ^ (q ⟨0, hB⟩ * cfgP c ⟨0, hB⟩) * U ⟨0, hB⟩ =
                  (3 : ℤ) ^ (q ⟨0, hB⟩ * cfgA c ⟨0, hB⟩) * U0 := by
              intro hB
              have hb := periodic_block_int (extBool (c.v ⟨0, hB⟩)) (cfgP c ⟨0, hB⟩)
                (z ⟨0, hB⟩) (q ⟨0, hB⟩) (hblock_per ⟨0, hB⟩)
              have hw0 : T^[q ⟨0, hB⟩ * cfgP c ⟨0, hB⟩] (z ⟨0, hB⟩) = w ⟨0, hB⟩ := by
                dsimp only [z, w]
                rw [← Function.iterate_add_apply, hp_eq ⟨0, hB⟩, add_comm]
              rw [hw0] at hb
              exact hb
            have hrec_blk : ∀ j (hj : j + 1 < B + 1),
                let j0 : Fin (B + 1) := ⟨j, by omega⟩
                let j1 : Fin (B + 1) := ⟨j + 1, hj⟩
                (2 : ℤ) ^ (q j1 * cfgP c j1 + cfgG c j0) * cfgD c j0 * U j1 =
                  (3 : ℤ) ^ (q j1 * cfgA c j1 + cfgR c j0) * cfgD c j1 * U j0 +
                    (3 : ℤ) ^ (q j1 * cfgA c j1) * cfgDelta c j hj := by
              intro j hj
              let j0 : Fin (B + 1) := ⟨j, by omega⟩
              let j1 : Fin (B + 1) := ⟨j + 1, hj⟩
              have hb1 := periodic_block_int (extBool (c.v j1)) (cfgP c j1)
                (z j1) (q j1) (hblock_per j1)
              have hw1 : T^[q j1 * cfgP c j1] (z j1) = w j1 := by
                dsimp only [z, w]
                rw [← Function.iterate_add_apply, hp_eq j1, add_comm]
              rw [hw1] at hb1
              obtain ⟨hg_eq, hu_j⟩ := hu_eq j hj
              have hgap_word := collatz_word_eq (extBool (c.u j0)) (w j0) (cfgG c j0) (fun i hi => by
                dsimp only [w]
                rw [← Function.iterate_add_apply, add_comm i]
                exact hu_j i hi)
              have hgap_end : T^[cfgG c j0] (w j0) = z j1 := by
                dsimp only [w, z]
                rw [← Function.iterate_add_apply, add_comm]
                have hle : gb.s j + q j0 * gb.p j ≤ gb.s (j + 1) := by
                  have h1 : q j0 * gb.p j ≤ gb.e j - gb.s j := Nat.div_mul_le_self _ _
                  have h2 := gb.hse j (by omega)
                  have h3 := (gb.hgap j hj).1
                  omega
                rw [hg_eq, Nat.add_sub_cancel' hle]
              rw [hgap_end] at hgap_word
              have hgap_int : (2 : ℤ) ^ cfgG c j0 * (z j1 : ℤ) =
                  (3 : ℤ) ^ cfgR c j0 * (w j0 : ℤ) + (cfgC c j0 : ℤ) := by
                exact_mod_cast hgap_word
              have hlink : (2 : ℤ) ^ cfgG c j0 * cfgD c j0 * (cfgD c j1 * (z j1 : ℤ) - (cfgS c j1 : ℤ)) =
                  (3 : ℤ) ^ cfgR c j0 * cfgD c j1 * U j0 + cfgDelta c j hj := by
                dsimp only [U, cfgDelta, j0, j1]
                calc
                  (2 : ℤ) ^ cfgG c j0 * cfgD c j0 * (cfgD c j1 * (z j1 : ℤ) - (cfgS c j1 : ℤ))
                      = cfgD c j0 * cfgD c j1 * ((2 : ℤ) ^ cfgG c j0 * (z j1 : ℤ)) -
                          (2 : ℤ) ^ cfgG c j0 * cfgD c j0 * (cfgS c j1 : ℤ) := by ring
                  _ = cfgD c j0 * cfgD c j1 * ((3 : ℤ) ^ cfgR c j0 * (w j0 : ℤ) + (cfgC c j0 : ℤ)) -
                          (2 : ℤ) ^ cfgG c j0 * cfgD c j0 * (cfgS c j1 : ℤ) := by rw [hgap_int]
                  _ = _ := by ring
              calc
                (2 : ℤ) ^ (q j1 * cfgP c j1 + cfgG c j0) * cfgD c j0 * U j1
                    = (2 : ℤ) ^ cfgG c j0 * cfgD c j0 * ((2 : ℤ) ^ (q j1 * cfgP c j1) * U j1) := by
                      rw [pow_add]; ring
                _ = (2 : ℤ) ^ cfgG c j0 * cfgD c j0 *
                      ((3 : ℤ) ^ (q j1 * cfgA c j1) * (cfgD c j1 * (z j1 : ℤ) - (cfgS c j1 : ℤ))) := by
                      dsimp only [U, cfgD, cfgS, cfgA]
                      rw [hb1]
                _ = (3 : ℤ) ^ (q j1 * cfgA c j1) *
                      ((2 : ℤ) ^ cfgG c j0 * cfgD c j0 * (cfgD c j1 * (z j1 : ℤ) - (cfgS c j1 : ℤ))) := by
                      ring
                _ = (3 : ℤ) ^ (q j1 * cfgA c j1) *
                      ((3 : ℤ) ^ cfgR c j0 * cfgD c j1 * U j0 + cfgDelta c j hj) := by rw [hlink]
                _ = (3 : ℤ) ^ (q j1 * cfgA c j1 + cfgR c j0) * cfgD c j1 * U j0 +
                      (3 : ℤ) ^ (q j1 * cfgA c j1) * cfgDelta c j hj := by rw [pow_add]; ring
            -- Unroll to j = B
            have hunr := unroll_blocks c q U U0 h0_blk hrec_blk B (Nat.lt_succ_self B)
            set N_of := fun t => ∑ i ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 ≤ t), q i * cfgP c i
            set K_of := fun t => ∑ i ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 ≤ t), q i * cfgA c i
            set G_of := fun t => ∑ i ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 < t), cfgG c i
            -- Rewrite hunr using cfgAlpha
            have hR_eq_suf : ∀ a,
                ∑ i ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => a ≤ i.1 ∧ i.1 < B), cfgR c i =
                  cfgSuffixR c a := by
              intro a; unfold cfgSuffixR
              refine Finset.sum_congr (by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := i.2; omega) (fun _ _ => rfl)
            have hD_eq_suf : ∀ a,
                ∏ i ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => a < i.1 ∧ i.1 ≤ B), cfgD c i =
                  cfgSuffixD c a := by
              intro a; unfold cfgSuffixD
              refine Finset.prod_congr (by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := i.2; omega) (fun _ _ => rfl)
            -- Define full vector V : Fin (B + 1) → ℤ
            let V : Fin (B + 1) → ℤ := fun m =>
              if m.1 = 0 then cfgAlpha c m * U0 * (3 : ℤ) ^ K_of B
              else cfgAlpha c m * (2 : ℤ) ^ (N_of (m.1 - 1) + G_of (m.1 - 1)) *
                (3 : ℤ) ^ (K_of B - K_of (m.1 - 1))
            let Phi : ℤ := (2 : ℤ) ^ (N_of B + G_of B) * cfgPrefixD c B * U ⟨B, Nat.lt_succ_self B⟩
            have hPhi_eq : Phi = ∑ m ∈ S, V m := by
              have hPhi_all : Phi = ∑ m : Fin (B + 1), V m := by
                have hsplit0 : (Finset.univ : Finset (Fin (B + 1))) =
                    insert ⟨0, Nat.zero_lt_succ B⟩
                      ((Finset.univ : Finset (Fin (B + 1))).filter (fun i => 1 ≤ i.1 ∧ i.1 ≤ B)) := by
                  ext i
                  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
                  by_cases h0 : i.1 = 0
                  · left; exact Fin.ext h0
                  · right; exact ⟨by omega, Nat.le_of_lt_succ i.2⟩
                have hnm0 : (⟨0, Nat.zero_lt_succ B⟩ : Fin (B + 1)) ∉
                    (Finset.univ : Finset (Fin (B + 1))).filter (fun i => 1 ≤ i.1 ∧ i.1 ≤ B) := by
                  simp
                rw [hsplit0, Finset.sum_insert hnm0]
                dsimp only [Phi]
                rw [hunr]
                congr 1
                · dsimp only [V, cfgAlpha]
                  simp only [↓reduceIte, ↓reduceDIte]
                  rw [hR_eq_suf 0, hD_eq_suf 0]
                · refine Finset.sum_congr rfl (fun m hm => ?_)
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
                  have hm0 : m.1 ≠ 0 := by omega
                  have hm1 : 1 ≤ m.1 := hm.1
                  dsimp only [V, cfgAlpha]
                  simp only [hm0, hm1, ↓reduceIte, ↓reduceDIte]
                  rw [hR_eq_suf m.1, hD_eq_suf m.1]
              rw [hPhi_all, eq_comm]
              refine Finset.sum_subset (Finset.subset_univ S) (fun m _ hmS => ?_)
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_ne_iff] at hmS
              dsimp only [V]
              simp [hmS.1, hmS.2]
            -- U0 ≠ 0 and U B ≠ 0 by distinctness
            have hU0_ne : U0 ≠ 0 := by
              intro h0_eq
              have hfix := fixed_point_of_U_zero (extBool (c.v ⟨0, Nat.zero_lt_succ B⟩))
                (cfgP c ⟨0, Nat.zero_lt_succ B⟩) (z ⟨0, Nat.zero_lt_succ B⟩)
                (by simpa using hblock_per ⟨0, Nat.zero_lt_succ B⟩ 0 (by have := hq_ge2 ⟨0, Nat.zero_lt_succ B⟩; omega))
                h0_eq
              dsimp only [z] at hfix
              rw [← Function.iterate_add_apply, hp_eq ⟨0, Nat.zero_lt_succ B⟩, add_comm] at hfix
              have hlt1 : gb.s 0 < gb.s 0 + gb.p 0 := by have := (gb.hp 0 (Nat.zero_lt_succ B)).1; omega
              have hlt2 : gb.s 0 + gb.p 0 < N := by
                have hq0 := hq_ge2 ⟨0, Nat.zero_lt_succ B⟩
                have hmul : q ⟨0, Nat.zero_lt_succ B⟩ * gb.p 0 ≤ gb.e 0 - gb.s 0 := Nat.div_mul_le_self _ _
                have h2p : 2 * gb.p 0 ≤ q ⟨0, Nat.zero_lt_succ B⟩ * gb.p 0 := Nat.mul_le_mul_right _ hq0
                have hse0 := gb.hse 0 (Nat.zero_lt_succ B)
                have he0N := gb.e_le_N 0 (Nat.zero_lt_succ B)
                have hp0 := (gb.hp 0 (Nat.zero_lt_succ B)).1
                omega
              exact hdist (gb.s 0) (gb.s 0 + gb.p 0) hlt1 hlt2 hfix.symm
            have hUB_ne : U ⟨B, Nat.lt_succ_self B⟩ ≠ 0 := by
              intro hB_eq
              have hZB_zero : cfgD c ⟨B, Nat.lt_succ_self B⟩ * (z ⟨B, Nat.lt_succ_self B⟩ : ℤ) -
                  (cfgS c ⟨B, Nat.lt_succ_self B⟩ : ℤ) = 0 := by
                have hb := periodic_block_int (extBool (c.v ⟨B, Nat.lt_succ_self B⟩))
                  (cfgP c ⟨B, Nat.lt_succ_self B⟩) (z ⟨B, Nat.lt_succ_self B⟩)
                  (q ⟨B, Nat.lt_succ_self B⟩) (hblock_per ⟨B, Nat.lt_succ_self B⟩)
                have hwB : T^[q ⟨B, Nat.lt_succ_self B⟩ * cfgP c ⟨B, Nat.lt_succ_self B⟩]
                    (z ⟨B, Nat.lt_succ_self B⟩) = w ⟨B, Nat.lt_succ_self B⟩ := by
                  dsimp only [z, w]
                  rw [← Function.iterate_add_apply, hp_eq ⟨B, Nat.lt_succ_self B⟩, add_comm]
                rw [hwB] at hb
                change (2 : ℤ) ^ _ * U ⟨B, Nat.lt_succ_self B⟩ = _ at hb
                rw [hB_eq, mul_zero] at hb
                exact (mul_eq_zero.mp hb.symm).resolve_left (by positivity)
              have hfix := fixed_point_of_U_zero (extBool (c.v ⟨B, Nat.lt_succ_self B⟩))
                (cfgP c ⟨B, Nat.lt_succ_self B⟩) (z ⟨B, Nat.lt_succ_self B⟩)
                (by simpa using hblock_per ⟨B, Nat.lt_succ_self B⟩ 0 (by have := hq_ge2 ⟨B, Nat.lt_succ_self B⟩; omega))
                hZB_zero
              dsimp only [z] at hfix
              rw [← Function.iterate_add_apply, hp_eq ⟨B, Nat.lt_succ_self B⟩, add_comm] at hfix
              have hlt1 : gb.s B < gb.s B + gb.p B := by have := (gb.hp B (Nat.lt_succ_self B)).1; omega
              have hlt2 : gb.s B + gb.p B < N := by
                have hqB := hq_ge2 ⟨B, Nat.lt_succ_self B⟩
                have hmul : q ⟨B, Nat.lt_succ_self B⟩ * gb.p B ≤ gb.e B - gb.s B := Nat.div_mul_le_self _ _
                have h2p : 2 * gb.p B ≤ q ⟨B, Nat.lt_succ_self B⟩ * gb.p B := Nat.mul_le_mul_right _ hqB
                have hseB := gb.hse B (Nat.lt_succ_self B)
                have heBN := gb.e_le_N B (Nat.lt_succ_self B)
                have hpB := (gb.hp B (Nat.lt_succ_self B)).1
                omega
              exact hdist (gb.s B) (gb.s B + gb.p B) hlt1 hlt2 hfix.symm
            have hPhi_ne : Phi ≠ 0 := by
              dsimp only [Phi]
              refine mul_ne_zero (mul_ne_zero (by positivity) ?_) hUB_ne
              unfold cfgPrefixD
              exact Finset.prod_ne_zero_iff.mpr (fun i _ => D_ne_zero (hvalid i))
            -- Construct vector v : Fin S.card → ℤ
            let v : Fin S.card → ℤ := fun i => V (e i).1
            have hv_ne_coord : ∀ i : Fin S.card, v i ≠ 0 := by
              intro i
              have hmS := (e i).2
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmS
              dsimp only [v, V]
              split_ifs with h0
              · have heq0 : (e i).1 = ⟨0, Nat.zero_lt_succ B⟩ := Fin.ext h0
                rw [heq0]
                exact mul_ne_zero (mul_ne_zero hα0_ne hU0_ne) (by positivity)
              · have hα_ne : cfgAlpha c (e i).1 ≠ 0 := hmS.resolve_left h0
                exact mul_ne_zero (mul_ne_zero hα_ne (by positivity)) (by positivity)
            have hv_ne : v ≠ 0 := fun h => hv_ne_coord ⟨0, by omega⟩ (congrFun h _)
            have hv_sum : ∑ i : Fin S.card, v i = Phi := by
              rw [hPhi_eq]
              calc
                ∑ i : Fin S.card, V (e i).1 = ∑ s : S, V s.1 := e.sum_comp (fun s : S => V s.1)
                _ = ∑ m ∈ S, V m := Finset.sum_attach S V
            -- Bound |U0| ≤ C_z * (x + 1)
            have hU0_bound : (U0.natAbs : ℝ) ≤ (C_z : ℝ) * ((x : ℝ) + 1) := by
              have hz0_le : z ⟨0, Nat.zero_lt_succ B⟩ ≤ 4 ^ G * (x + 1) := by
                have hwalk : ∀ k, T^[k] x ≤ 4 ^ k * (x + 1) := by
                  intro k
                  induction k with
                  | zero => simp
                  | succ k ihk =>
                    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
                    have hstep := collatz_step_eq (T^[k] x)
                    split_ifs at hstep <;> omega
                have hs0 := gb.hs0
                exact (hwalk (gb.s 0)).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hs0))
              have hU0_nat : U0.natAbs ≤ D0_abs * (4 ^ G * (x + 1)) + S0_val := by
                dsimp only [U0, D0_abs, S0_val]
                have h1 : (cfgD c ⟨0, Nat.zero_lt_succ B⟩ * (z ⟨0, Nat.zero_lt_succ B⟩ : ℤ) -
                    (cfgS c ⟨0, Nat.zero_lt_succ B⟩ : ℤ)).natAbs ≤
                    (cfgD c ⟨0, Nat.zero_lt_succ B⟩).natAbs * z ⟨0, Nat.zero_lt_succ B⟩ +
                    cfgS c ⟨0, Nat.zero_lt_succ B⟩ := by
                  calc _ ≤ (cfgD c ⟨0, Nat.zero_lt_succ B⟩ * (z ⟨0, Nat.zero_lt_succ B⟩ : ℤ)).natAbs +
                          (-(cfgS c ⟨0, Nat.zero_lt_succ B⟩ : ℤ)).natAbs := Int.natAbs_add_le _ _
                    _ = (cfgD c ⟨0, Nat.zero_lt_succ B⟩).natAbs * z ⟨0, Nat.zero_lt_succ B⟩ +
                          cfgS c ⟨0, Nat.zero_lt_succ B⟩ := by simp [Int.natAbs_mul]
                exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hz0_le) _)
              have hU0_nat2 : U0.natAbs ≤ C_z * (x + 1) := by
                have : D0_abs * (4 ^ G * (x + 1)) + S0_val ≤ (D0_abs * (4 ^ G + 1) + S0_val + 1) * (x + 1) := by
                  nlinarith
                exact hU0_nat.trans this
              exact_mod_cast hU0_nat2
            -- Bound K_of B ≤ N_of B and G_of B ≤ C_G
            have hK_le_N : ∀ t, K_of t ≤ N_of t := by
              intro t
              dsimp only [K_of, N_of]
              refine Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (wordOdd_le _ _))
            have hK_diff_le : ∀ t ≤ B, K_of B - K_of t ≤ N_of B - N_of t := by
              intro t ht
              have hsplit_N : N_of B = N_of t + ∑ i ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => t < i.1 ∧ i.1 ≤ B), q i * cfgP c i := by
                dsimp only [N_of]
                rw [← Finset.sum_union]
                · congr 1; ext i; simp; omega
                · rw [Finset.disjoint_left]; intro i hi1 hi2; simp at hi1 hi2; omega
              have hsplit_K : K_of B = K_of t + ∑ i ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => t < i.1 ∧ i.1 ≤ B), q i * cfgA c i := by
                dsimp only [K_of]
                rw [← Finset.sum_union]
                · congr 1; ext i; simp; omega
                · rw [Finset.disjoint_left]; intro i hi1 hi2; simp at hi1 hi2; omega
              rw [hsplit_N, hsplit_K, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
              exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (wordOdd_le _ _))
            have hG_le : ∀ t, G_of t ≤ C_G := by
              intro t
              dsimp only [G_of, C_G]
              calc ∑ i ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 < t), cfgG c i
                  ≤ ∑ _i ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 < t), (L + G) :=
                    Finset.sum_le_sum (fun i _ => Nat.le_of_lt_succ (c.g i).2)
                _ ≤ (B + 1) * (L + G) := by
                    rw [Finset.sum_const, smul_eq_mul]
                    exact Nat.mul_le_mul_right _ (by simpa [Fintype.card_fin] using Finset.card_le_univ ((Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 < t)))
            -- Check Subspace Theorem inequality
            by_cases hineq :
                (∏ i : Fin S.card, |((1 *ᵥ v) i : ℝ)| * padicAbs 2 ((sumFirstMatrix S.card *ᵥ v) i) *
                  padicAbs 3 ((1 *ᵥ v) i)) < (vecHeight v : ℝ) ^ (-ε)
            · -- Hyperplane hit!
              have hL2_ne : ∀ i : Fin S.card, (sumFirstMatrix S.card *ᵥ v) i ≠ 0 := by
                intro i
                by_cases hi0 : i.1 = 0
                · have : i = ⟨0, by omega⟩ := Fin.ext hi0
                  rw [this, sumFirstMatrix_mulVec_zero, hv_sum]
                  exact hPhi_ne
                · rw [sumFirstMatrix_mulVec_pos v i hi0]
                  exact hv_ne_coord i
              obtain ⟨a, ha_mem, ha_sum⟩ := hH_hit v hv_ne
                (fun i => by simpa using hv_ne_coord i)
                hL2_ne
                (fun i => by simpa using hv_ne_coord i)
                hineq
              have ha_ne : a ≠ 0 := hH_ne a ha_mem
              -- Extract a short block j0 via exists_small_gap_of_dvd_sum!
              have hN_mono : ∀ i j, i ≤ j → N_of i ≤ N_of j := fun i j hij =>
                Finset.sum_le_sum_of_subset (fun k hk => by simp at hk ⊢; omega)
              have hG_mono : ∀ i j, i ≤ j → G_of i ≤ G_of j := fun i j hij =>
                Finset.sum_le_sum_of_subset (fun k hk => by simp at hk ⊢; omega)
              have hshort_hit : ∃ j0 : Fin (B + 1), gb.e j0.1 - gb.s j0.1 ≤ M_short := by
                let i0 : Fin S.card := ⟨0, by omega⟩
                by_cases ha0 : a i0 = 0
                · -- Case a 0 = 0
                  let I_idx : Finset (Fin S.card) := Finset.univ.filter (fun i => a i ≠ 0)
                  have hI_idx_ne : I_idx.Nonempty := by
                    by_contra hemp
                    rw [Finset.not_nonempty_iff_eq_empty] at hemp
                    apply ha_ne; ext i
                    by_contra hi; exact Finset.notMem_empty i (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
                  let I : Finset (Fin (B + 1)) := I_idx.image (fun i => (e i).1)
                  have hI_ne : I.Nonempty := hI_idx_ne.image _
                  have hI_pos : ∀ m ∈ I, 1 ≤ m.1 := by
                    intro m hm
                    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
                    have hi_ne : a i ≠ 0 := (Finset.mem_filter.mp hi).2
                    have hi_ne0 : i ≠ i0 := fun h => hi_ne (h ▸ ha0)
                    have hm_ne0 : (e i).1 ≠ ⟨0, Nat.zero_lt_succ B⟩ := fun h =>
                      hi_ne0 (e.injective (Subtype.ext (h.trans he0.symm)))
                    have : (e i).1.1 ≠ 0 := fun h => hm_ne0 (Fin.ext h)
                    omega
                  let b : Fin (B + 1) → ℤ := fun m =>
                    if hm : m ∈ S then a (e.symm ⟨m, hm⟩) * cfgAlpha c m else 0
                  have hb_ne : ∀ m ∈ I, b m ≠ 0 := by
                    intro m hm
                    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
                    have hi_ne : a i ≠ 0 := (Finset.mem_filter.mp hi).2
                    have hmS : (e i).1 ∈ S := (e i).2
                    have hpos : 1 ≤ (e i).1.1 := hI_pos _ hm
                    have hα_ne : cfgAlpha c (e i).1 ≠ 0 := by
                      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmS
                      exact hmS.resolve_left (by omega)
                    dsimp only [b]
                    rw [dif_pos hmS]
                    have hsymm : e.symm ⟨(e i).1, hmS⟩ = i := by
                      have : (⟨(e i).1, hmS⟩ : S) = e i := rfl
                      rw [this, Equiv.symm_apply_apply]
                    rw [hsymm]
                    exact mul_ne_zero hi_ne hα_ne
                  have hsum_zero : ∑ m ∈ I, b m * (2 : ℤ) ^ (N_of (m.1 - 1) + G_of (m.1 - 1)) *
                      (3 : ℤ) ^ (K_of B - K_of (m.1 - 1)) = 0 := by
                    rw [Finset.sum_image (fun i _ j _ h => e.injective (Subtype.ext h))]
                    calc
                      ∑ i ∈ I_idx, b (e i).1 * (2 : ℤ) ^ (N_of ((e i).1.1 - 1) + G_of ((e i).1.1 - 1)) *
                          (3 : ℤ) ^ (K_of B - K_of ((e i).1.1 - 1))
                          = ∑ i ∈ I_idx, a i * v i := by
                            refine Finset.sum_congr rfl (fun i hi => ?_)
                            have hmS : (e i).1 ∈ S := (e i).2
                            have hpos : 1 ≤ (e i).1.1 := hI_pos _ (Finset.mem_image_of_mem _ hi)
                            have hsymm : e.symm ⟨(e i).1, hmS⟩ = i := by
                              have : (⟨(e i).1, hmS⟩ : S) = e i := rfl
                              rw [this, Equiv.symm_apply_apply]
                            dsimp only [b, v, V]
                            rw [dif_pos hmS, hsymm, if_neg (by omega)]
                            ring
                      _ = ∑ i : Fin S.card, a i * v i := by
                            refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
                            simp only [I_idx, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
                            rw [hi, zero_mul]
                      _ = 0 := ha_sum
                  obtain ⟨m, hmI, hsmall⟩ := exists_small_gap_of_dvd_sum N_of G_of K_of
                    hN_mono hG_mono I hI_ne hI_pos b hb_ne (N_of B + G_of B)
                    (fun m _ => add_le_add (hN_mono _ _ (by omega)) (hG_mono _ _ (by omega)))
                    (by rw [show B + 1 - 1 = B by omega, hsum_zero]; exact dvd_zero _)
                  -- N_of m - N_of (m - 1) = q m * p m
                  have hN_diff : N_of m.1 - N_of (m.1 - 1) = q m * cfgP c m := by
                    have hmpos := hI_pos m hmI
                    have hfil : (Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 ≤ m.1) =
                        insert m ((Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 ≤ m.1 - 1)) := by
                      ext i; simp [Fin.ext_iff]; omega
                    have hnm : m ∉ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 ≤ m.1 - 1) := by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
                    dsimp only [N_of]
                    rw [hfil, Finset.sum_insert hnm, Nat.add_sub_cancel]
                  rw [hN_diff, hp_eq m] at hsmall
                  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmI
                  have hb_le_MH : (b (e i).1).natAbs ≤ M_H := by
                    have hmS : (e i).1 ∈ S := (e i).2
                    have hsymm : e.symm ⟨(e i).1, hmS⟩ = i := by
                      have : (⟨(e i).1, hmS⟩ : S) = e i := rfl
                      rw [this, Equiv.symm_apply_apply]
                    dsimp only [b]
                    rw [dif_pos hmS, hsymm]
                    have h1 : (a i * cfgAlpha c (e i).1).natAbs ≤
                        ((a i0 - a i) * cfgAlpha c (e i).1).natAbs + (a i * cfgAlpha c (e i).1).natAbs :=
                      Nat.le_add_left _ _
                    have h2 : ((a i0 - a i) * cfgAlpha c (e i).1).natAbs + (a i * cfgAlpha c (e i).1).natAbs ≤
                        Finset.univ.sup (fun j : Fin S.card =>
                          ((a i0 - a j) * cfgAlpha c (e j).1).natAbs + (a j * cfgAlpha c (e j).1).natAbs) :=
                      Finset.le_sup (f := fun j : Fin S.card =>
                          ((a i0 - a j) * cfgAlpha c (e j).1).natAbs + (a j * cfgAlpha c (e j).1).natAbs) (Finset.mem_univ i)
                    have h3 : Finset.univ.sup (fun j : Fin S.card =>
                          ((a i0 - a j) * cfgAlpha c (e j).1).natAbs + (a j * cfgAlpha c (e j).1).natAbs) ≤ M_H := by
                      dsimp only [M_H, i0]
                      exact Finset.le_sup (f := fun a => Finset.univ.sup (fun j : Fin S.card =>
                          ((a ⟨0, by omega⟩ - a j) * cfgAlpha c (e j).1).natAbs + (a j * cfgAlpha c (e j).1).natAbs)) ha_mem
                    exact h1.trans (h2.trans h3)
                  refine ⟨(e i).1, ?_⟩
                  have hrem : gb.e (e i).1.1 - gb.s (e i).1.1 < q (e i).1 * gb.p (e i).1.1 + gb.p (e i).1.1 := by
                    dsimp only [q]
                    have hdiv := Nat.div_add_mod (gb.e (e i).1.1 - gb.s (e i).1.1) (gb.p (e i).1.1)
                    have hmod := Nat.mod_lt (gb.e (e i).1.1 - gb.s (e i).1.1) (gb.hp _ (e i).1.2).1
                    rw [Nat.mul_comm] at hdiv
                    omega
                  have hpL := (gb.hp (e i).1.1 (e i).1.2).2
                  have hM : M_H + L ≤ M_short := le_max_right _ _
                  omega
                · -- Case a 0 ≠ 0
                  let I_idx : Finset (Fin S.card) := Finset.univ.filter (fun i => a i0 - a i ≠ 0)
                  have hI_idx_ne : I_idx.Nonempty := by
                    by_contra hemp
                    rw [Finset.not_nonempty_iff_eq_empty] at hemp
                    have hall : ∀ i : Fin S.card, a i = a i0 := by
                      intro i
                      have hni : i ∉ I_idx := hemp ▸ Finset.notMem_empty i
                      simp only [I_idx, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hni
                      linarith
                    have h00 : a i0 * Phi = 0 := by
                      rw [← hv_sum, Finset.mul_sum]
                      calc ∑ i : Fin S.card, a i0 * v i = ∑ i : Fin S.card, a i * v i :=
                            Finset.sum_congr rfl (fun i _ => by rw [hall i])
                        _ = 0 := ha_sum
                    exact (mul_ne_zero ha0 hPhi_ne) h00
                  let I : Finset (Fin (B + 1)) := I_idx.image (fun i => (e i).1)
                  have hI_ne : I.Nonempty := hI_idx_ne.image _
                  have hI_pos : ∀ m ∈ I, 1 ≤ m.1 := by
                    intro m hm
                    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
                    have hi_ne : a i0 - a i ≠ 0 := (Finset.mem_filter.mp hi).2
                    have hi_ne0 : i ≠ i0 := fun h => hi_ne (by rw [h, sub_self])
                    have hm_ne0 : (e i).1 ≠ ⟨0, Nat.zero_lt_succ B⟩ := fun h =>
                      hi_ne0 (e.injective (Subtype.ext (h.trans he0.symm)))
                    have : (e i).1.1 ≠ 0 := fun h => hm_ne0 (Fin.ext h)
                    omega
                  let b : Fin (B + 1) → ℤ := fun m =>
                    if hm : m ∈ S then (a i0 - a (e.symm ⟨m, hm⟩)) * cfgAlpha c m else 0
                  have hb_ne : ∀ m ∈ I, b m ≠ 0 := by
                    intro m hm
                    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
                    have hi_ne : a i0 - a i ≠ 0 := (Finset.mem_filter.mp hi).2
                    have hmS : (e i).1 ∈ S := (e i).2
                    have hpos : 1 ≤ (e i).1.1 := hI_pos _ hm
                    have hα_ne : cfgAlpha c (e i).1 ≠ 0 := by
                      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmS
                      exact hmS.resolve_left (by omega)
                    dsimp only [b]
                    rw [dif_pos hmS]
                    have hsymm : e.symm ⟨(e i).1, hmS⟩ = i := by
                      have : (⟨(e i).1, hmS⟩ : S) = e i := rfl
                      rw [this, Equiv.symm_apply_apply]
                    rw [hsymm]
                    exact mul_ne_zero hi_ne hα_ne
                  have hsum_eq : ∑ m ∈ I, b m * (2 : ℤ) ^ (N_of (m.1 - 1) + G_of (m.1 - 1)) *
                      (3 : ℤ) ^ (K_of B - K_of (m.1 - 1)) = a i0 * Phi := by
                    rw [Finset.sum_image (fun i _ j _ h => e.injective (Subtype.ext h))]
                    calc
                      ∑ i ∈ I_idx, b (e i).1 * (2 : ℤ) ^ (N_of ((e i).1.1 - 1) + G_of ((e i).1.1 - 1)) *
                          (3 : ℤ) ^ (K_of B - K_of ((e i).1.1 - 1))
                          = ∑ i ∈ I_idx, (a i0 - a i) * v i := by
                            refine Finset.sum_congr rfl (fun i hi => ?_)
                            have hmS : (e i).1 ∈ S := (e i).2
                            have hpos : 1 ≤ (e i).1.1 := hI_pos _ (Finset.mem_image_of_mem _ hi)
                            have hsymm : e.symm ⟨(e i).1, hmS⟩ = i := by
                              have : (⟨(e i).1, hmS⟩ : S) = e i := rfl
                              rw [this, Equiv.symm_apply_apply]
                            dsimp only [b, v, V]
                            rw [dif_pos hmS, hsymm, if_neg (by omega)]
                            ring
                      _ = ∑ i : Fin S.card, (a i0 - a i) * v i := by
                            refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
                            simp only [I_idx, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
                            rw [hi, zero_mul]
                      _ = a i0 * ∑ i : Fin S.card, v i - ∑ i : Fin S.card, a i * v i := by
                            simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
                      _ = a i0 * Phi := by rw [hv_sum, ha_sum, sub_zero]
                  have hdvd_Phi : (2 : ℤ) ^ (N_of B + G_of B) ∣ a i0 * Phi := by
                    dsimp only [Phi]
                    exact ⟨a i0 * cfgPrefixD c B * U ⟨B, Nat.lt_succ_self B⟩, by ring⟩
                  obtain ⟨m, hmI, hsmall⟩ := exists_small_gap_of_dvd_sum N_of G_of K_of
                    hN_mono hG_mono I hI_ne hI_pos b hb_ne (N_of B + G_of B)
                    (fun m _ => add_le_add (hN_mono _ _ (by omega)) (hG_mono _ _ (by omega)))
                    (by rw [show B + 1 - 1 = B by omega, hsum_eq]; exact hdvd_Phi)
                  have hN_diff : N_of m.1 - N_of (m.1 - 1) = q m * cfgP c m := by
                    have hmpos := hI_pos m hmI
                    have hfil : (Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 ≤ m.1) =
                        insert m ((Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 ≤ m.1 - 1)) := by
                      ext i; simp [Fin.ext_iff]; omega
                    have hnm : m ∉ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 ≤ m.1 - 1) := by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
                    dsimp only [N_of]
                    rw [hfil, Finset.sum_insert hnm, Nat.add_sub_cancel]
                  rw [hN_diff, hp_eq m] at hsmall
                  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmI
                  have hb_le_MH : (b (e i).1).natAbs ≤ M_H := by
                    have hmS : (e i).1 ∈ S := (e i).2
                    have hsymm : e.symm ⟨(e i).1, hmS⟩ = i := by
                      have : (⟨(e i).1, hmS⟩ : S) = e i := rfl
                      rw [this, Equiv.symm_apply_apply]
                    dsimp only [b]
                    rw [dif_pos hmS, hsymm]
                    have h1 : ((a i0 - a i) * cfgAlpha c (e i).1).natAbs ≤
                        ((a i0 - a i) * cfgAlpha c (e i).1).natAbs + (a i * cfgAlpha c (e i).1).natAbs :=
                      Nat.le_add_right _ _
                    have h2 : ((a i0 - a i) * cfgAlpha c (e i).1).natAbs + (a i * cfgAlpha c (e i).1).natAbs ≤
                        Finset.univ.sup (fun j : Fin S.card =>
                          ((a i0 - a j) * cfgAlpha c (e j).1).natAbs + (a j * cfgAlpha c (e j).1).natAbs) :=
                      Finset.le_sup (f := fun j : Fin S.card =>
                          ((a i0 - a j) * cfgAlpha c (e j).1).natAbs + (a j * cfgAlpha c (e j).1).natAbs) (Finset.mem_univ i)
                    have h3 : Finset.univ.sup (fun j : Fin S.card =>
                          ((a i0 - a j) * cfgAlpha c (e j).1).natAbs + (a j * cfgAlpha c (e j).1).natAbs) ≤ M_H := by
                      dsimp only [M_H, i0]
                      exact Finset.le_sup (f := fun a => Finset.univ.sup (fun j : Fin S.card =>
                          ((a ⟨0, by omega⟩ - a j) * cfgAlpha c (e j).1).natAbs + (a j * cfgAlpha c (e j).1).natAbs)) ha_mem
                    exact h1.trans (h2.trans h3)
                  refine ⟨(e i).1, ?_⟩
                  have hrem : gb.e (e i).1.1 - gb.s (e i).1.1 < q (e i).1 * gb.p (e i).1.1 + gb.p (e i).1.1 := by
                    dsimp only [q]
                    have hdiv := Nat.div_add_mod (gb.e (e i).1.1 - gb.s (e i).1.1) (gb.p (e i).1.1)
                    have hmod := Nat.mod_lt (gb.e (e i).1.1 - gb.s (e i).1.1) (gb.hp _ (e i).1.2).1
                    rw [Nat.mul_comm] at hdiv
                    omega
                  have hpL := (gb.hp (e i).1.1 (e i).1.2).2
                  have hM : M_H + L ≤ M_short := le_max_right _ _
                  omega
              obtain ⟨j0, hj0⟩ := hshort_hit
              exact absurd hj0 (not_le.mpr (hshort_any j0))
            · -- Subspace Theorem inequality FAILS: direct bound!
              push Not at hineq
              -- Upper bound on LHS product
              have hprod_le : (∏ i : Fin S.card, |((1 *ᵥ v) i : ℝ)| *
                  padicAbs 2 ((sumFirstMatrix S.card *ᵥ v) i) * padicAbs 3 ((1 *ᵥ v) i)) ≤
                  C_prod_val * ((x : ℝ) + 1) * (2 : ℝ) ^ (-(N_of B : ℤ)) := by
                let i0 : Fin S.card := ⟨0, by omega⟩
                have hsplit : ∏ i : Fin S.card, |((1 *ᵥ v) i : ℝ)| *
                    padicAbs 2 ((sumFirstMatrix S.card *ᵥ v) i) * padicAbs 3 ((1 *ᵥ v) i) =
                    (|((1 *ᵥ v) i0 : ℝ)| * padicAbs 2 ((sumFirstMatrix S.card *ᵥ v) i0) * padicAbs 3 ((1 *ᵥ v) i0)) *
                    ∏ i ∈ Finset.univ.erase i0, |((1 *ᵥ v) i : ℝ)| *
                      padicAbs 2 ((sumFirstMatrix S.card *ᵥ v) i) * padicAbs 3 ((1 *ᵥ v) i) :=
                  (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)).symm
                rw [hsplit]
                -- Factor i = i0
                have h0_le : |((1 *ᵥ v) i0 : ℝ)| * padicAbs 2 ((sumFirstMatrix S.card *ᵥ v) i0) *
                    padicAbs 3 ((1 *ᵥ v) i0) ≤ (C_α : ℝ) * (C_z : ℝ) * ((x : ℝ) + 1) * (2 : ℝ) ^ (-(N_of B : ℤ)) := by
                  rw [Matrix.one_mulVec, sumFirstMatrix_mulVec_zero, hv_sum]
                  have hv0 : v i0 = cfgAlpha c ⟨0, Nat.zero_lt_succ B⟩ * U0 * (3 : ℤ) ^ K_of B := by
                    dsimp only [v, V]; rw [he0]; simp
                  have h3 : padicAbs 3 (v i0) ≤ (3 : ℝ) ^ (-(K_of B : ℤ)) := by
                    apply aD Nat.prime_three (hv_ne_coord i0)
                    rw [hv0, Int.natAbs_mul, Int.natAbs_pow]
                    exact dvd_mul_left _ _
                  have h2 : padicAbs 2 Phi ≤ (2 : ℝ) ^ (-(N_of B : ℤ)) := by
                    apply aD Nat.prime_two hPhi_ne
                    dsimp only [Phi]
                    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
                    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (Nat.le_add_right _ _)) _) _
                  have hinf : |(v i0 : ℝ)| ≤ (C_α : ℝ) * (C_z : ℝ) * ((x : ℝ) + 1) * (3 : ℝ) ^ K_of B := by
                    rw [hv0]
                    push_cast
                    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ K_of B)]
                    have hα : |(cfgAlpha c ⟨0, Nat.zero_lt_succ B⟩ : ℝ)| ≤ (C_α : ℝ) := by
                      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
                      exact_mod_cast (Finset.le_sup (f := fun m => (cfgAlpha c m).natAbs)
                        (Finset.mem_univ _)).trans (Nat.le_succ _)
                    have hU0' : |(U0 : ℝ)| ≤ (C_z : ℝ) * ((x : ℝ) + 1) := by
                      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]; exact hU0_bound
                    have hmul := mul_le_mul hα hU0' (abs_nonneg _) (by positivity)
                    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (K_of B)]
                  calc
                    |(v i0 : ℝ)| * padicAbs 2 Phi * padicAbs 3 (v i0)
                        ≤ ((C_α : ℝ) * (C_z : ℝ) * ((x : ℝ) + 1) * (3 : ℝ) ^ K_of B) *
                            (2 : ℝ) ^ (-(N_of B : ℤ)) * (3 : ℝ) ^ (-(K_of B : ℤ)) := by
                          gcongr
                          · exact a0 3 (v i0)
                          · exact a0 2 Phi
                    _ = (C_α : ℝ) * (C_z : ℝ) * ((x : ℝ) + 1) * (2 : ℝ) ^ (-(N_of B : ℤ)) *
                          ((3 : ℝ) ^ K_of B * (3 : ℝ) ^ (-(K_of B : ℤ))) := by ring
                    _ = (C_α : ℝ) * (C_z : ℝ) * ((x : ℝ) + 1) * (2 : ℝ) ^ (-(N_of B : ℤ)) := by
                          rw [pz 3 (by norm_num), mul_one]
                -- Factors i ≠ i0
                have hrest_le : ∏ i ∈ Finset.univ.erase i0, |((1 *ᵥ v) i : ℝ)| *
                    padicAbs 2 ((sumFirstMatrix S.card *ᵥ v) i) * padicAbs 3 ((1 *ᵥ v) i) ≤
                    (C_α : ℝ) ^ (S.card - 1) := by
                  have hterm : ∀ i ∈ Finset.univ.erase i0,
                      |((1 *ᵥ v) i : ℝ)| * padicAbs 2 ((sumFirstMatrix S.card *ᵥ v) i) *
                        padicAbs 3 ((1 *ᵥ v) i) ≤ (C_α : ℝ) := by
                    intro i hi
                    have hi_ne0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
                    rw [Matrix.one_mulVec, sumFirstMatrix_mulVec_pos v i hi_ne0]
                    have hm_ne0 : (e i).1.1 ≠ 0 := fun h =>
                      hi_ne0 (congrArg Fin.val (e.injective (Subtype.ext ((Fin.ext h).trans he0.symm))))
                    have hvi : v i = cfgAlpha c (e i).1 *
                        (((2 ^ (N_of ((e i).1.1 - 1) + G_of ((e i).1.1 - 1)) *
                          3 ^ (K_of B - K_of ((e i).1.1 - 1)) : ℕ) : ℤ)) := by
                      dsimp only [v, V]; rw [if_neg hm_ne0]; push_cast; ring
                    rw [hvi, aM Nat.prime_two, aM Nat.prime_three]
                    push_cast
                    rw [abs_mul]
                    have hu1 := u1 (N_of ((e i).1.1 - 1) + G_of ((e i).1.1 - 1)) (K_of B - K_of ((e i).1.1 - 1))
                    push_cast at hu1
                    have heq : |(cfgAlpha c (e i).1 : ℝ)| * |((2 : ℝ) ^ (N_of ((e i).1.1 - 1) + G_of ((e i).1.1 - 1)) *
                          (3 : ℝ) ^ (K_of B - K_of ((e i).1.1 - 1)))| *
                        (padicAbs 2 (cfgAlpha c (e i).1) *
                          padicAbs 2 ((2 : ℤ) ^ (N_of ((e i).1.1 - 1) + G_of ((e i).1.1 - 1)) *
                            (3 : ℤ) ^ (K_of B - K_of ((e i).1.1 - 1)))) *
                        (padicAbs 3 (cfgAlpha c (e i).1) *
                          padicAbs 3 ((2 : ℤ) ^ (N_of ((e i).1.1 - 1) + G_of ((e i).1.1 - 1)) *
                            (3 : ℤ) ^ (K_of B - K_of ((e i).1.1 - 1)))) =
                        |(cfgAlpha c (e i).1 : ℝ)| * padicAbs 2 (cfgAlpha c (e i).1) *
                          padicAbs 3 (cfgAlpha c (e i).1) *
                        (|((2 : ℝ) ^ (N_of ((e i).1.1 - 1) + G_of ((e i).1.1 - 1)) *
                          (3 : ℝ) ^ (K_of B - K_of ((e i).1.1 - 1)))| *
                          padicAbs 2 ((2 : ℤ) ^ (N_of ((e i).1.1 - 1) + G_of ((e i).1.1 - 1)) *
                            (3 : ℤ) ^ (K_of B - K_of ((e i).1.1 - 1))) *
                          padicAbs 3 ((2 : ℤ) ^ (N_of ((e i).1.1 - 1) + G_of ((e i).1.1 - 1)) *
                            (3 : ℤ) ^ (K_of B - K_of ((e i).1.1 - 1)))) := by ring
                    rw [heq, hu1, mul_one]
                    have hα : |(cfgAlpha c (e i).1 : ℝ)| ≤ (C_α : ℝ) := by
                      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
                      exact_mod_cast (Finset.le_sup (f := fun m => (cfgAlpha c m).natAbs)
                        (Finset.mem_univ _)).trans (Nat.le_succ _)
                    have h21 : padicAbs 2 (cfgAlpha c (e i).1) ≤ 1 := a1 (by omega) _
                    have h31 : padicAbs 3 (cfgAlpha c (e i).1) ≤ 1 := a1 (by omega) _
                    calc |(cfgAlpha c (e i).1 : ℝ)| * padicAbs 2 (cfgAlpha c (e i).1) *
                          padicAbs 3 (cfgAlpha c (e i).1)
                        ≤ (C_α : ℝ) * 1 * 1 := by
                          gcongr
                          · exact a0 3 _
                          · exact a0 2 _
                      _ = (C_α : ℝ) := by ring
                  calc ∏ i ∈ Finset.univ.erase i0, |((1 *ᵥ v) i : ℝ)| *
                          padicAbs 2 ((sumFirstMatrix S.card *ᵥ v) i) * padicAbs 3 ((1 *ᵥ v) i)
                      ≤ ∏ _i ∈ Finset.univ.erase i0, (C_α : ℝ) := by
                        have hprod_aux : ∀ t : Finset (Fin S.card),
                            (∀ i ∈ t, 0 ≤ |((1 *ᵥ v) i : ℝ)| * padicAbs 2 ((sumFirstMatrix S.card *ᵥ v) i) * padicAbs 3 ((1 *ᵥ v) i)) →
                            (∀ i ∈ t, |((1 *ᵥ v) i : ℝ)| * padicAbs 2 ((sumFirstMatrix S.card *ᵥ v) i) * padicAbs 3 ((1 *ᵥ v) i) ≤ (C_α : ℝ)) →
                            ∏ i ∈ t, |((1 *ᵥ v) i : ℝ)| * padicAbs 2 ((sumFirstMatrix S.card *ᵥ v) i) * padicAbs 3 ((1 *ᵥ v) i) ≤ ∏ _i ∈ t, (C_α : ℝ) := by
                          intro t
                          induction t using Finset.induction_on with
                          | empty => intros; simp
                          | @insert a s ha ih =>
                            intro h0 h1
                            rw [Finset.prod_insert ha, Finset.prod_insert ha]
                            exact mul_le_mul (h1 a (Finset.mem_insert_self a s))
                              (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
                              (Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))) (by positivity)
                        exact hprod_aux _ (fun i _ => mul_nonneg (mul_nonneg (abs_nonneg _) (a0 2 _)) (a0 3 _)) hterm
                    _ = (C_α : ℝ) ^ (S.card - 1) := by
                        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
                          Finset.card_univ, Fintype.card_fin]
                calc _ ≤ ((C_α : ℝ) * (C_z : ℝ) * ((x : ℝ) + 1) * (2 : ℝ) ^ (-(N_of B : ℤ))) *
                        (C_α : ℝ) ^ (S.card - 1) :=
                      mul_le_mul h0_le hrest_le
                        (Finset.prod_nonneg (fun i _ => mul_nonneg (mul_nonneg (abs_nonneg _) (a0 2 _)) (a0 3 _)))
                        (by positivity)
                  _ = C_prod_val * ((x : ℝ) + 1) * (2 : ℝ) ^ (-(N_of B : ℤ)) := by
                      dsimp only [C_prod_val]
                      have hpow : (C_α : ℝ) * (C_α : ℝ) ^ (S.card - 1) = (C_α : ℝ) ^ S.card := by
                        conv_rhs => rw [show S.card = (S.card - 1) + 1 by omega, pow_succ']
                      calc ((C_α : ℝ) * (C_z : ℝ) * ((x : ℝ) + 1) * (2 : ℝ) ^ (-(N_of B : ℤ))) *
                              (C_α : ℝ) ^ (S.card - 1)
                          = ((C_α : ℝ) * (C_α : ℝ) ^ (S.card - 1)) * (C_z : ℝ) * ((x : ℝ) + 1) *
                              (2 : ℝ) ^ (-(N_of B : ℤ)) := by ring
                        _ = _ := by rw [hpow]
              -- Upper bound on vecHeight v
              have hH_le : (vecHeight v : ℝ) ≤ C_H_val * ((x : ℝ) + 1) * (3 : ℝ) ^ N_of B := by
                have hcoord : ∀ i : Fin S.card, ((v i).natAbs : ℝ) ≤
                    C_H_val * ((x : ℝ) + 1) * (3 : ℝ) ^ N_of B := by
                  intro i
                  have hα : ((cfgAlpha c (e i).1).natAbs : ℝ) ≤ (C_α : ℝ) := by
                    exact_mod_cast (Finset.le_sup (f := fun m => (cfgAlpha c m).natAbs)
                      (Finset.mem_univ _)).trans (Nat.le_succ _)
                  dsimp only [v, V, C_H_val]
                  split_ifs with h0
                  · rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
                    push_cast
                    have h3K : (3 : ℝ) ^ K_of B ≤ (3 : ℝ) ^ N_of B :=
                      pow_le_pow_right₀ (by norm_num) (hK_le_N B)
                    have h2G : (1 : ℝ) ≤ (2 : ℝ) ^ C_G := one_le_pow₀ (by norm_num)
                    have hmul := mul_le_mul hα hU0_bound (by positivity) (by positivity)
                    calc ((cfgAlpha c (e i).1).natAbs : ℝ) * (U0.natAbs : ℝ) * (3 : ℝ) ^ K_of B
                        ≤ ((C_α : ℝ) * ((C_z : ℝ) * ((x : ℝ) + 1))) * (3 : ℝ) ^ N_of B :=
                          mul_le_mul hmul h3K (by positivity) (by positivity)
                      _ ≤ ((C_α : ℝ) * (C_z : ℝ) * (2 : ℝ) ^ C_G) * ((x : ℝ) + 1) * (3 : ℝ) ^ N_of B := by
                          have hpos : (0 : ℝ) ≤ (C_α : ℝ) * (C_z : ℝ) * ((x : ℝ) + 1) * (3 : ℝ) ^ N_of B := by positivity
                          calc ((C_α : ℝ) * ((C_z : ℝ) * ((x : ℝ) + 1))) * (3 : ℝ) ^ N_of B
                              = ((C_α : ℝ) * (C_z : ℝ) * ((x : ℝ) + 1) * (3 : ℝ) ^ N_of B) * 1 := by ring
                            _ ≤ ((C_α : ℝ) * (C_z : ℝ) * ((x : ℝ) + 1) * (3 : ℝ) ^ N_of B) * (2 : ℝ) ^ C_G :=
                                mul_le_mul_of_nonneg_left h2G hpos
                            _ = _ := by ring
                  · rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
                    push_cast
                    have h23 : (2 : ℝ) ^ (N_of ((e i).1.1 - 1) + G_of ((e i).1.1 - 1)) *
                        (3 : ℝ) ^ (K_of B - K_of ((e i).1.1 - 1)) ≤
                        (2 : ℝ) ^ C_G * (3 : ℝ) ^ N_of B := by
                      rw [pow_add]
                      have hG1 : (2 : ℝ) ^ G_of ((e i).1.1 - 1) ≤ (2 : ℝ) ^ C_G :=
                        pow_le_pow_right₀ (by norm_num) (hG_le _)
                      have h2le3 : (2 : ℝ) ^ N_of ((e i).1.1 - 1) ≤ (3 : ℝ) ^ N_of ((e i).1.1 - 1) :=
                        pow_le_pow_left₀ (by norm_num) (by norm_num) _
                      have hK1 : (3 : ℝ) ^ (K_of B - K_of ((e i).1.1 - 1)) ≤
                          (3 : ℝ) ^ (N_of B - N_of ((e i).1.1 - 1)) :=
                        pow_le_pow_right₀ (by norm_num) (hK_diff_le _ (by omega))
                      have hN_le : N_of ((e i).1.1 - 1) ≤ N_of B :=
                        Finset.sum_le_sum_of_subset (fun k hk => by simp at hk ⊢; omega)
                      calc (2 : ℝ) ^ N_of ((e i).1.1 - 1) * (2 : ℝ) ^ G_of ((e i).1.1 - 1) *
                              (3 : ℝ) ^ (K_of B - K_of ((e i).1.1 - 1))
                          ≤ (3 : ℝ) ^ N_of ((e i).1.1 - 1) * (2 : ℝ) ^ C_G *
                              (3 : ℝ) ^ (N_of B - N_of ((e i).1.1 - 1)) := by gcongr
                        _ = (2 : ℝ) ^ C_G * ((3 : ℝ) ^ N_of ((e i).1.1 - 1) *
                              (3 : ℝ) ^ (N_of B - N_of ((e i).1.1 - 1))) := by ring
                        _ = (2 : ℝ) ^ C_G * (3 : ℝ) ^ N_of B := by
                              rw [← pow_add, Nat.add_sub_of_le hN_le]
                    have hCz1 : (1 : ℝ) ≤ (C_z : ℝ) * ((x : ℝ) + 1) := by
                      have : 1 ≤ C_z * (x + 1) := Nat.mul_pos (by dsimp only [C_z]; omega) (by omega)
                      exact_mod_cast this
                    calc ((cfgAlpha c (e i).1).natAbs : ℝ) *
                            (2 : ℝ) ^ (N_of ((e i).1.1 - 1) + G_of ((e i).1.1 - 1)) *
                            (3 : ℝ) ^ (K_of B - K_of ((e i).1.1 - 1))
                        = ((cfgAlpha c (e i).1).natAbs : ℝ) *
                            ((2 : ℝ) ^ (N_of ((e i).1.1 - 1) + G_of ((e i).1.1 - 1)) *
                            (3 : ℝ) ^ (K_of B - K_of ((e i).1.1 - 1))) := by ring
                      _ ≤ (C_α : ℝ) * ((2 : ℝ) ^ C_G * (3 : ℝ) ^ N_of B) :=
                            mul_le_mul hα h23 (by positivity) (by positivity)
                      _ ≤ (C_α : ℝ) * (C_z : ℝ) * (2 : ℝ) ^ C_G * ((x : ℝ) + 1) * (3 : ℝ) ^ N_of B := by
                            have hpos : (0 : ℝ) ≤ (C_α : ℝ) * (2 : ℝ) ^ C_G * (3 : ℝ) ^ N_of B := by positivity
                            calc (C_α : ℝ) * ((2 : ℝ) ^ C_G * (3 : ℝ) ^ N_of B)
                                = ((C_α : ℝ) * (2 : ℝ) ^ C_G * (3 : ℝ) ^ N_of B) * 1 := by ring
                              _ ≤ ((C_α : ℝ) * (2 : ℝ) ^ C_G * (3 : ℝ) ^ N_of B) * ((C_z : ℝ) * ((x : ℝ) + 1)) :=
                                  mul_le_mul_of_nonneg_left hCz1 hpos
                              _ = _ := by ring
                -- Convert sup to ≤
                have hsup : ∃ i : Fin S.card, vecHeight v = (v i).natAbs := by
                  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ
                    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i => (v i).natAbs)
                  exact ⟨i, hi⟩
                obtain ⟨i, hi⟩ := hsup
                rw [hi]; exact hcoord i
              -- Combine hineq, hprod_le, hH_le
              have hvH_pos : (0 : ℝ) < (vecHeight v : ℝ) := by
                have h1 : 0 < (v ⟨0, by omega⟩).natAbs := Int.natAbs_pos.mpr (hv_ne_coord _)
                exact_mod_cast lt_of_lt_of_le h1 (Finset.le_sup (f := fun i => (v i).natAbs) (Finset.mem_univ _))
              have hbase_pos : (0 : ℝ) < C_H_val * ((x : ℝ) + 1) * (3 : ℝ) ^ N_of B := by positivity
              have hrpow_le : (C_H_val * ((x : ℝ) + 1) * (3 : ℝ) ^ N_of B) ^ (-ε) ≤ (vecHeight v : ℝ) ^ (-ε) := by
                rw [Real.rpow_neg hbase_pos.le, Real.rpow_neg hvH_pos.le]
                exact inv_anti₀ (Real.rpow_pos_of_pos hvH_pos ε) (Real.rpow_le_rpow hvH_pos.le hH_le hε_pos.le)
              have hcomb : (C_H_val * ((x : ℝ) + 1) * (3 : ℝ) ^ N_of B) ^ (-ε) ≤
                  C_prod_val * ((x : ℝ) + 1) * (2 : ℝ) ^ (-(N_of B : ℤ)) :=
                hrpow_le.trans (hineq.trans hprod_le)
              -- Rearrange to 2^(N_of B) ≤ (C_prod * C_H^ε) * (x + 1)^(1 + ε) * 3^(ε * N_of B)
              have h2N_le : (2 : ℝ) ^ N_of B ≤
                  (C_prod_val * C_H_val ^ ε + 1) * ((x : ℝ) + 1) ^ (1 + ε) *
                    ((3 : ℝ) ^ N_of B) ^ ε := by
                rw [Real.rpow_neg hbase_pos.le, zpow_neg, zpow_natCast] at hcomb
                have h1 := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ N_of B))
                  (Real.rpow_pos_of_pos hbase_pos ε).le
                field_simp [(Real.rpow_pos_of_pos hbase_pos ε).ne',
                  (by positivity : (0 : ℝ) < (2 : ℝ) ^ N_of B).ne'] at h1
                rw [Real.mul_rpow (by positivity) (by positivity),
                  Real.mul_rpow (by positivity) (by positivity)] at h1
                have hx1 : ((x : ℝ) + 1) * ((x : ℝ) + 1) ^ ε = ((x : ℝ) + 1) ^ (1 + ε) := by
                  rw [Real.rpow_add (by positivity), Real.rpow_one]
                have h2 : (2 : ℝ) ^ N_of B ≤
                    (C_prod_val * C_H_val ^ ε) * ((x : ℝ) + 1) ^ (1 + ε) * ((3 : ℝ) ^ N_of B) ^ ε := by
                  calc (2 : ℝ) ^ N_of B
                      ≤ C_prod_val * ((x : ℝ) + 1) *
                          (C_H_val ^ ε * ((x : ℝ) + 1) ^ ε * ((3 : ℝ) ^ N_of B) ^ ε) := by linarith
                    _ = (C_prod_val * C_H_val ^ ε) * (((x : ℝ) + 1) * ((x : ℝ) + 1) ^ ε) *
                          ((3 : ℝ) ^ N_of B) ^ ε := by ring
                    _ = _ := by rw [hx1]
                have h3 : (0 : ℝ) ≤ ((x : ℝ) + 1) ^ (1 + ε) * ((3 : ℝ) ^ N_of B) ^ ε := by positivity
                nlinarith
              -- Take log_2
              have hlog_ineq : (N_of B : ℝ) ≤
                  Real.logb 2 (C_prod_val * C_H_val ^ ε + 1) +
                  (1 + ε) * Real.logb 2 ((x : ℝ) + 1) +
                  ε * (N_of B : ℝ) * Real.logb 2 3 := by
                have hL : Real.logb 2 ((2 : ℝ) ^ N_of B) = (N_of B : ℝ) := by
                  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
                have hle_log := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2N_le
                rw [hL, Real.logb_mul (by positivity) (by positivity),
                  Real.logb_mul (by positivity) (by positivity),
                  Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
                  Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
                  Real.logb_pow] at hle_log
                linarith
              have hNB_le : (N_of B : ℝ) ≤
                  (1 + η) * Real.logb 2 ((x : ℝ) + 1) +
                  Real.logb 2 (C_prod_val * C_H_val ^ ε + 1) / (1 - ε * Real.logb 2 3) := by
                have h1 : (1 - ε * Real.logb 2 3) * (N_of B : ℝ) ≤
                    (1 + ε) * Real.logb 2 ((x : ℝ) + 1) + Real.logb 2 (C_prod_val * C_H_val ^ ε + 1) := by
                  linarith
                have h2 := (le_div_iff₀ hdenom_pos).mpr (by linarith : (N_of B : ℝ) * (1 - ε * Real.logb 2 3) ≤
                    (1 + ε) * Real.logb 2 ((x : ℝ) + 1) + Real.logb 2 (C_prod_val * C_H_val ^ ε + 1))
                rw [add_div, mul_div_right_comm] at h2
                have hlogx : 0 ≤ Real.logb 2 ((x : ℝ) + 1) :=
                  Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ x + 1))
                have h3 : (1 + ε) / (1 - ε * Real.logb 2 3) * Real.logb 2 ((x : ℝ) + 1) ≤
                    (1 + η) * Real.logb 2 ((x : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_right hratio_le hlogx
                linarith
              -- Relate N to N_of B
              have hN_diff : N ≤ N_of B + (B + 2) * (L + G) := by
                have hblocks : ∀ j < B + 1, gb.e j ≤
                    (∑ i ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 ≤ j),
                      q i * cfgP c i) + (j + 1) * (L + G) := by
                  intro j
                  induction j with
                  | zero =>
                    intro _
                    have hfil : (Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 ≤ 0) =
                        {⟨0, Nat.zero_lt_succ B⟩} := by
                      ext i
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                      exact ⟨fun h => Fin.ext (by change i.1 = 0; omega), fun h => by subst h; exact Nat.le_refl _⟩
                    rw [hfil, Finset.sum_singleton, hp_eq ⟨0, Nat.zero_lt_succ B⟩]
                    have hdiv := Nat.div_add_mod (gb.e 0 - gb.s 0) (gb.p 0)
                    have hmod := Nat.mod_lt (gb.e 0 - gb.s 0) (gb.hp 0 (Nat.zero_lt_succ B)).1
                    have hpL := (gb.hp 0 (Nat.zero_lt_succ B)).2
                    have hs0 := gb.hs0
                    have hse0 := gb.hse 0 (Nat.zero_lt_succ B)
                    dsimp only [q]
                    rw [Nat.mul_comm] at hdiv
                    omega
                  | succ j ihj =>
                    intro hj
                    have ih' := ihj (by omega)
                    have hfil : (Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 ≤ j + 1) =
                        insert ⟨j + 1, hj⟩ ((Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 ≤ j)) := by
                      ext i; simp [Fin.ext_iff]; omega
                    have hnm : (⟨j + 1, hj⟩ : Fin (B + 1)) ∉
                        (Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 ≤ j) := by simp
                    rw [hfil, Finset.sum_insert hnm, hp_eq ⟨j + 1, hj⟩]
                    have hdiv := Nat.div_add_mod (gb.e (j + 1) - gb.s (j + 1)) (gb.p (j + 1))
                    have hmod := Nat.mod_lt (gb.e (j + 1) - gb.s (j + 1)) (gb.hp (j + 1) hj).1
                    have hpL := (gb.hp (j + 1) hj).2
                    have hgap := gb.hgap j hj
                    have hse := gb.hse (j + 1) hj
                    have hq_def : q ⟨j + 1, hj⟩ = (gb.e (j + 1) - gb.s (j + 1)) / gb.p (j + 1) := rfl
                    rw [hq_def]
                    dsimp only
                    rw [Nat.mul_comm] at hdiv
                    have : (j + 1 + 1) * (L + G) = (j + 1) * (L + G) + (L + G) := by ring
                    omega
                have heB := hblocks B (Nat.lt_succ_self B)
                have hendB := gb.hend (Nat.zero_lt_succ B)
                simp only [Nat.add_sub_cancel] at hendB
                have : (B + 2) * (L + G) = (B + 1) * (L + G) + (L + G) := by ring
                dsimp only [N_of]
                omega
              have hN_real : (N : ℝ) ≤ (N_of B : ℝ) + ((B + 2) * (L + G) : ℝ) := by exact_mod_cast hN_diff
              have hsub_le : C_sub ≤ max C_ih C_sub := le_max_right _ _
              dsimp only [C_sub] at hsub_le
              linarith
        · -- Case S.card = 1: direct 2-adic bound (no Subspace Theorem needed!)
          have hS_eq : S = {⟨0, Nat.zero_lt_succ B⟩} := by
            have h1 : S.card = 1 := by
              have hpos : 0 < S.card := Finset.card_pos.mpr ⟨_, h0S⟩
              omega
            obtain ⟨m, hm⟩ := Finset.card_eq_one.mp h1
            rw [hm] at h0S ⊢
            rw [Finset.mem_singleton.mp h0S]
          obtain ⟨C_ih, hC_ih⟩ := ihB (2 * G + 2 * L)
          let D0_abs : ℕ := (cfgD c ⟨0, Nat.zero_lt_succ B⟩).natAbs
          let S0_val : ℕ := cfgS c ⟨0, Nat.zero_lt_succ B⟩
          let C_z : ℕ := (D0_abs * (4 ^ G + 1) + S0_val) + 1
          let C_α0 : ℕ := (cfgAlpha c ⟨0, Nat.zero_lt_succ B⟩).natAbs + 1
          let C_dir : ℝ := Real.logb 2 ((C_α0 : ℝ) * (C_z : ℝ)) + ((B + 2) * (L + G) : ℝ)
          refine ⟨max C_ih C_dir, fun x N hx hdist gb hp_eq hv_eq hu_eq => ?_⟩
          let q : Fin (B + 1) → ℕ := fun j => (gb.e j.1 - gb.s j.1) / gb.p j.1
          by_cases hshort_any : ∃ j : Fin (B + 1), gb.e j.1 - gb.s j.1 ≤ 2 * L
          · obtain ⟨j0, hj0⟩ := hshort_any
            exact (hC_ih x N hx hdist ⟨gb.deleteClean j0.1 j0.2 hj0⟩).trans
              (by linarith [le_max_left C_ih C_dir])
          · push Not at hshort_any
            have hq_ge2 : ∀ j : Fin (B + 1), 2 ≤ q j := by
              intro j
              have hlen := hshort_any j
              have hpj := gb.hp j.1 j.2
              dsimp only [q]
              exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
            let z : Fin (B + 1) → ℕ := fun j => T^[gb.s j.1] x
            let w : Fin (B + 1) → ℕ := fun j => T^[gb.s j.1 + q j * gb.p j.1] x
            let U : Fin (B + 1) → ℤ := fun j => cfgD c j * (w j : ℤ) - (cfgS c j : ℤ)
            let U0 : ℤ := cfgD c ⟨0, Nat.zero_lt_succ B⟩ * (z ⟨0, Nat.zero_lt_succ B⟩ : ℤ) -
              (cfgS c ⟨0, Nat.zero_lt_succ B⟩ : ℤ)
            have hblock_per : ∀ j : Fin (B + 1), ∀ m < q j, ∀ i < cfgP c j,
                (T^[m * cfgP c j + i] (z j) % 2 = 1) ↔ extBool (c.v j) i = true := by
              intro j m hm i hi
              rw [hp_eq j] at hi ⊢
              dsimp only [z]
              rw [← Function.iterate_add_apply, add_comm (m * gb.p j.1 + i)]
              have hper_m : ∀ k ≤ m, T^[gb.s j.1 + k * gb.p j.1 + i] x % 2 =
                  T^[gb.s j.1 + i] x % 2 := by
                intro k
                induction k with
                | zero => intro _; simp
                | succ k ihk =>
                  intro hk
                  have hlt_e : gb.s j.1 + k * gb.p j.1 + i + gb.p j.1 < gb.e j.1 := by
                    have hq_mul : q j * gb.p j.1 ≤ gb.e j.1 - gb.s j.1 := Nat.div_mul_le_self _ _
                    have hk1 : (k + 1) * gb.p j.1 + i < q j * gb.p j.1 := by
                      calc (k + 1) * gb.p j.1 + i < (k + 1) * gb.p j.1 + gb.p j.1 := by omega
                        _ = (k + 2) * gb.p j.1 := by ring
                        _ ≤ q j * gb.p j.1 := Nat.mul_le_mul_right _ (by omega)
                    have hse := gb.hse j.1 j.2
                    calc gb.s j.1 + k * gb.p j.1 + i + gb.p j.1
                        = gb.s j.1 + ((k + 1) * gb.p j.1 + i) := by ring
                      _ < gb.s j.1 + q j * gb.p j.1 := by omega
                      _ ≤ gb.e j.1 := by omega
                  have hstep := gb.hper j.1 j.2 (gb.s j.1 + k * gb.p j.1 + i) (by omega) hlt_e
                  rw [← ihk (by omega), show gb.s j.1 + (k + 1) * gb.p j.1 + i =
                    gb.s j.1 + k * gb.p j.1 + i + gb.p j.1 by ring]
                  exact hstep.symm
              rw [show gb.s j.1 + (m * gb.p j.1 + i) = gb.s j.1 + m * gb.p j.1 + i by omega,
                hper_m m le_rfl]
              exact hv_eq j i hi
            have h0_blk : ∀ hB : 0 < B + 1,
                (2 : ℤ) ^ (q ⟨0, hB⟩ * cfgP c ⟨0, hB⟩) * U ⟨0, hB⟩ =
                  (3 : ℤ) ^ (q ⟨0, hB⟩ * cfgA c ⟨0, hB⟩) * U0 := by
              intro hB
              have hb := periodic_block_int (extBool (c.v ⟨0, hB⟩)) (cfgP c ⟨0, hB⟩)
                (z ⟨0, hB⟩) (q ⟨0, hB⟩) (hblock_per ⟨0, hB⟩)
              have hw0 : T^[q ⟨0, hB⟩ * cfgP c ⟨0, hB⟩] (z ⟨0, hB⟩) = w ⟨0, hB⟩ := by
                dsimp only [z, w]; rw [← Function.iterate_add_apply, hp_eq ⟨0, hB⟩, add_comm]
              rw [hw0] at hb; exact hb
            have hrec_blk : ∀ j (hj : j + 1 < B + 1),
                let j0 : Fin (B + 1) := ⟨j, by omega⟩
                let j1 : Fin (B + 1) := ⟨j + 1, hj⟩
                (2 : ℤ) ^ (q j1 * cfgP c j1 + cfgG c j0) * cfgD c j0 * U j1 =
                  (3 : ℤ) ^ (q j1 * cfgA c j1 + cfgR c j0) * cfgD c j1 * U j0 +
                    (3 : ℤ) ^ (q j1 * cfgA c j1) * cfgDelta c j hj := by
              intro j hj
              let j0 : Fin (B + 1) := ⟨j, by omega⟩
              let j1 : Fin (B + 1) := ⟨j + 1, hj⟩
              have hb1 := periodic_block_int (extBool (c.v j1)) (cfgP c j1)
                (z j1) (q j1) (hblock_per j1)
              have hw1 : T^[q j1 * cfgP c j1] (z j1) = w j1 := by
                dsimp only [z, w]; rw [← Function.iterate_add_apply, hp_eq j1, add_comm]
              rw [hw1] at hb1
              obtain ⟨hg_eq, hu_j⟩ := hu_eq j hj
              have hgap_word := collatz_word_eq (extBool (c.u j0)) (w j0) (cfgG c j0) (fun i hi => by
                dsimp only [w]; rw [← Function.iterate_add_apply, add_comm i]; exact hu_j i hi)
              have hgap_end : T^[cfgG c j0] (w j0) = z j1 := by
                dsimp only [w, z]; rw [← Function.iterate_add_apply, add_comm]
                have hle : gb.s j + q j0 * gb.p j ≤ gb.s (j + 1) := by
                  have h1 : q j0 * gb.p j ≤ gb.e j - gb.s j := Nat.div_mul_le_self _ _
                  have h2 := gb.hse j (by omega); have h3 := (gb.hgap j hj).1; omega
                rw [hg_eq, Nat.add_sub_cancel' hle]
              rw [hgap_end] at hgap_word
              have hgap_int : (2 : ℤ) ^ cfgG c j0 * (z j1 : ℤ) =
                  (3 : ℤ) ^ cfgR c j0 * (w j0 : ℤ) + (cfgC c j0 : ℤ) := by exact_mod_cast hgap_word
              have hlink : (2 : ℤ) ^ cfgG c j0 * cfgD c j0 * (cfgD c j1 * (z j1 : ℤ) - (cfgS c j1 : ℤ)) =
                  (3 : ℤ) ^ cfgR c j0 * cfgD c j1 * U j0 + cfgDelta c j hj := by
                dsimp only [U, cfgDelta, j0, j1]
                calc (2 : ℤ) ^ cfgG c j0 * cfgD c j0 * (cfgD c j1 * (z j1 : ℤ) - (cfgS c j1 : ℤ))
                    = cfgD c j0 * cfgD c j1 * ((2 : ℤ) ^ cfgG c j0 * (z j1 : ℤ)) -
                        (2 : ℤ) ^ cfgG c j0 * cfgD c j0 * (cfgS c j1 : ℤ) := by ring
                  _ = cfgD c j0 * cfgD c j1 * ((3 : ℤ) ^ cfgR c j0 * (w j0 : ℤ) + (cfgC c j0 : ℤ)) -
                        (2 : ℤ) ^ cfgG c j0 * cfgD c j0 * (cfgS c j1 : ℤ) := by rw [hgap_int]
                  _ = _ := by ring
              calc (2 : ℤ) ^ (q j1 * cfgP c j1 + cfgG c j0) * cfgD c j0 * U j1
                  = (2 : ℤ) ^ cfgG c j0 * cfgD c j0 * ((2 : ℤ) ^ (q j1 * cfgP c j1) * U j1) := by
                    rw [pow_add]; ring
                _ = (2 : ℤ) ^ cfgG c j0 * cfgD c j0 *
                      ((3 : ℤ) ^ (q j1 * cfgA c j1) * (cfgD c j1 * (z j1 : ℤ) - (cfgS c j1 : ℤ))) := by
                    dsimp only [U, cfgD, cfgS, cfgA]
                    rw [hb1]
                _ = (3 : ℤ) ^ (q j1 * cfgA c j1) *
                      ((2 : ℤ) ^ cfgG c j0 * cfgD c j0 * (cfgD c j1 * (z j1 : ℤ) - (cfgS c j1 : ℤ))) := by ring
                _ = (3 : ℤ) ^ (q j1 * cfgA c j1) *
                      ((3 : ℤ) ^ cfgR c j0 * cfgD c j1 * U j0 + cfgDelta c j hj) := by rw [hlink]
                _ = (3 : ℤ) ^ (q j1 * cfgA c j1 + cfgR c j0) * cfgD c j1 * U j0 +
                      (3 : ℤ) ^ (q j1 * cfgA c j1) * cfgDelta c j hj := by rw [pow_add]; ring
            have hunr := unroll_blocks c q U U0 h0_blk hrec_blk B (Nat.lt_succ_self B)
            set N_of := fun t => ∑ i ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 ≤ t), q i * cfgP c i
            set K_of := fun t => ∑ i ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 ≤ t), q i * cfgA c i
            set G_of := fun t => ∑ i ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 < t), cfgG c i
            have hR_eq_suf : ∀ a,
                ∑ i ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => a ≤ i.1 ∧ i.1 < B), cfgR c i =
                  cfgSuffixR c a := by
              intro a; unfold cfgSuffixR
              refine Finset.sum_congr (by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := i.2; omega) (fun _ _ => rfl)
            have hD_eq_suf : ∀ a,
                ∏ i ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => a < i.1 ∧ i.1 ≤ B), cfgD c i =
                  cfgSuffixD c a := by
              intro a; unfold cfgSuffixD
              refine Finset.prod_congr (by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := i.2; omega) (fun _ _ => rfl)
            -- All m ≥ 1 have cfgAlpha c m = 0!
            have hrest_zero : ∑ m ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => 1 ≤ i.1 ∧ i.1 ≤ B),
                cfgPrefixD c (m.1 - 1) * (if hm1 : 1 ≤ m.1 then cfgDelta c (m.1 - 1) (by omega) else 0) *
                  (3 : ℤ) ^ (∑ i ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => m.1 ≤ i.1 ∧ i.1 < B), cfgR c i) *
                  (∏ i ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => m.1 < i.1 ∧ i.1 ≤ B), cfgD c i) *
                  (2 : ℤ) ^ (N_of (m.1 - 1) + G_of (m.1 - 1)) * (3 : ℤ) ^ (K_of B - K_of (m.1 - 1)) = 0 := by
              refine Finset.sum_eq_zero (fun m hm => ?_)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
              have hm_notS : m ∉ S := by
                rw [hS_eq, Finset.mem_singleton]
                intro h; have := congrArg Fin.val h; dsimp only at this; omega
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_ne_iff] at hm_notS
              have hαm := hm_notS.2
              unfold cfgAlpha at hαm
              rw [dif_neg (by omega)] at hαm
              have hm1 : 1 ≤ m.1 := hm.1
              simp only [hm1, ↓reduceDIte]
              rw [hR_eq_suf m.1, hD_eq_suf m.1, hαm, zero_mul, zero_mul]
            dsimp only at hunr
            dsimp only [N_of, K_of, G_of] at hrest_zero
            rw [hrest_zero, add_zero, hR_eq_suf 0, hD_eq_suf 0] at hunr
            have hα0_def : cfgAlpha c ⟨0, Nat.zero_lt_succ B⟩ =
                (3 : ℤ) ^ cfgSuffixR c 0 * cfgSuffixD c 0 := by
              unfold cfgAlpha; simp
            rw [← hα0_def] at hunr
            -- 2^(N_of B) divides α0 * U0 * 3^(K_of B), and U0 ≠ 0
            have hU0_ne : U0 ≠ 0 := by
              intro h0_eq
              have hfix := fixed_point_of_U_zero (extBool (c.v ⟨0, Nat.zero_lt_succ B⟩))
                (cfgP c ⟨0, Nat.zero_lt_succ B⟩) (z ⟨0, Nat.zero_lt_succ B⟩)
                (by simpa using hblock_per ⟨0, Nat.zero_lt_succ B⟩ 0 (by have := hq_ge2 ⟨0, Nat.zero_lt_succ B⟩; omega))
                h0_eq
              dsimp only [z] at hfix
              rw [← Function.iterate_add_apply, hp_eq ⟨0, Nat.zero_lt_succ B⟩, add_comm] at hfix
              have hlt1 : gb.s 0 < gb.s 0 + gb.p 0 := by have := (gb.hp 0 (Nat.zero_lt_succ B)).1; omega
              have hlt2 : gb.s 0 + gb.p 0 < N := by
                have hq0 := hq_ge2 ⟨0, Nat.zero_lt_succ B⟩
                have hmul : q ⟨0, Nat.zero_lt_succ B⟩ * gb.p 0 ≤ gb.e 0 - gb.s 0 := Nat.div_mul_le_self _ _
                have h2p : 2 * gb.p 0 ≤ q ⟨0, Nat.zero_lt_succ B⟩ * gb.p 0 := Nat.mul_le_mul_right _ hq0
                have hse0 := gb.hse 0 (Nat.zero_lt_succ B)
                have he0N := gb.e_le_N 0 (Nat.zero_lt_succ B)
                have hp0 := (gb.hp 0 (Nat.zero_lt_succ B)).1
                omega
              exact hdist (gb.s 0) (gb.s 0 + gb.p 0) hlt1 hlt2 hfix.symm
            have hdvd2 : (2 : ℤ) ^ N_of B ∣ cfgAlpha c ⟨0, Nat.zero_lt_succ B⟩ * U0 * (3 : ℤ) ^ K_of B := by
              dsimp only [N_of, K_of]
              rw [← hunr]
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (Nat.le_add_right _ _)) _) _
            have hdvd_nat : 2 ^ N_of B ∣
                (cfgAlpha c ⟨0, Nat.zero_lt_succ B⟩ * U0).natAbs * 3 ^ K_of B := by
              have h := Int.natAbs_dvd_natAbs.mpr hdvd2
              simpa [Int.natAbs_mul, Int.natAbs_pow] using h
            have hdvd_aU : 2 ^ N_of B ∣ (cfgAlpha c ⟨0, Nat.zero_lt_succ B⟩ * U0).natAbs :=
              ((by decide : Nat.Coprime 2 3).pow _ _).dvd_of_dvd_mul_right hdvd_nat
            have hle_2N : 2 ^ N_of B ≤ C_α0 * C_z * (x + 1) := by
              have hpos_aU : 0 < (cfgAlpha c ⟨0, Nat.zero_lt_succ B⟩ * U0).natAbs :=
                Int.natAbs_pos.mpr (mul_ne_zero hα0_ne hU0_ne)
              have h1 : 2 ^ N_of B ≤ (cfgAlpha c ⟨0, Nat.zero_lt_succ B⟩).natAbs * U0.natAbs := by
                rw [← Int.natAbs_mul]; exact Nat.le_of_dvd hpos_aU hdvd_aU
              have hz0_le : z ⟨0, Nat.zero_lt_succ B⟩ ≤ 4 ^ G * (x + 1) := by
                have hwalk : ∀ k, T^[k] x ≤ 4 ^ k * (x + 1) := by
                  intro k; induction k with
                  | zero => simp
                  | succ k ihk =>
                    rw [Function.iterate_succ_apply', pow_succ]
                    have hmul : 4 ^ k * 4 * (x + 1) = 4 * (4 ^ k * (x + 1)) := by ring
                    have hstep := collatz_step_eq (T^[k] x); split_ifs at hstep <;> omega
                exact (hwalk (gb.s 0)).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) gb.hs0))
              have hU0_nat : U0.natAbs ≤ C_z * (x + 1) := by
                have hA : U0.natAbs ≤ D0_abs * (4 ^ G * (x + 1)) + S0_val := by
                  dsimp only [U0, D0_abs, S0_val]
                  calc _ ≤ (cfgD c ⟨0, Nat.zero_lt_succ B⟩ * (z ⟨0, Nat.zero_lt_succ B⟩ : ℤ)).natAbs +
                          (-(cfgS c ⟨0, Nat.zero_lt_succ B⟩ : ℤ)).natAbs := Int.natAbs_add_le _ _
                    _ = (cfgD c ⟨0, Nat.zero_lt_succ B⟩).natAbs * z ⟨0, Nat.zero_lt_succ B⟩ +
                          cfgS c ⟨0, Nat.zero_lt_succ B⟩ := by simp [Int.natAbs_mul]
                    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hz0_le) _
                dsimp only [C_z]; nlinarith
              have hα_le : (cfgAlpha c ⟨0, Nat.zero_lt_succ B⟩).natAbs ≤ C_α0 := Nat.le_succ _
              calc 2 ^ N_of B ≤ C_α0 * (C_z * (x + 1)) := h1.trans (Nat.mul_le_mul hα_le hU0_nat)
                _ = C_α0 * C_z * (x + 1) := by ring
            have hNB_log : (N_of B : ℝ) ≤ Real.logb 2 ((x : ℝ) + 1) + Real.logb 2 ((C_α0 : ℝ) * (C_z : ℝ)) := by
              have hr : ((2 : ℝ) ^ N_of B) ≤ ((C_α0 : ℝ) * (C_z : ℝ)) * ((x : ℝ) + 1) := by
                exact_mod_cast hle_2N
              have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hr
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
                Real.logb_mul (by positivity) (by positivity)] at hlog
              linarith
            have hN_diff : N ≤ N_of B + (B + 2) * (L + G) := by
              have hblocks : ∀ j < B + 1, gb.e j ≤
                  (∑ i ∈ (Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 ≤ j),
                    q i * cfgP c i) + (j + 1) * (L + G) := by
                intro j; induction j with
                | zero =>
                  intro _
                  have hfil : (Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 ≤ 0) =
                      {⟨0, Nat.zero_lt_succ B⟩} := by
                    ext i
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                    exact ⟨fun h => Fin.ext (by change i.1 = 0; omega), fun h => by subst h; exact Nat.le_refl _⟩
                  rw [hfil, Finset.sum_singleton, hp_eq ⟨0, Nat.zero_lt_succ B⟩]
                  have hdiv := Nat.div_add_mod (gb.e 0 - gb.s 0) (gb.p 0)
                  have hmod := Nat.mod_lt (gb.e 0 - gb.s 0) (gb.hp 0 (Nat.zero_lt_succ B)).1
                  have hpL := (gb.hp 0 (Nat.zero_lt_succ B)).2
                  have hs0 := gb.hs0; have hse0 := gb.hse 0 (Nat.zero_lt_succ B)
                  dsimp only [q]; rw [Nat.mul_comm] at hdiv; omega
                | succ j ihj =>
                  intro hj
                  have ih' := ihj (by omega)
                  have hfil : (Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 ≤ j + 1) =
                      insert ⟨j + 1, hj⟩ ((Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 ≤ j)) := by
                    ext i; simp [Fin.ext_iff]; omega
                  have hnm : (⟨j + 1, hj⟩ : Fin (B + 1)) ∉
                      (Finset.univ : Finset (Fin (B + 1))).filter (fun i => i.1 ≤ j) := by simp
                  rw [hfil, Finset.sum_insert hnm, hp_eq ⟨j + 1, hj⟩]
                  have hdiv := Nat.div_add_mod (gb.e (j + 1) - gb.s (j + 1)) (gb.p (j + 1))
                  have hmod := Nat.mod_lt (gb.e (j + 1) - gb.s (j + 1)) (gb.hp (j + 1) hj).1
                  have hpL := (gb.hp (j + 1) hj).2
                  have hgap := gb.hgap j hj; have hse := gb.hse (j + 1) hj
                  have hq_def : q ⟨j + 1, hj⟩ = (gb.e (j + 1) - gb.s (j + 1)) / gb.p (j + 1) := rfl
                  rw [hq_def]
                  dsimp only
                  rw [Nat.mul_comm] at hdiv
                  have : (j + 1 + 1) * (L + G) = (j + 1) * (L + G) + (L + G) := by ring
                  omega
              have heB := hblocks B (Nat.lt_succ_self B)
              have hendB := gb.hend (Nat.zero_lt_succ B)
              simp only [Nat.add_sub_cancel] at hendB
              have : (B + 2) * (L + G) = (B + 1) * (L + G) + (L + G) := by ring
              dsimp only [N_of]
              omega
            have hN_real : (N : ℝ) ≤ (N_of B : ℝ) + ((B + 2) * (L + G) : ℝ) := by exact_mod_cast hN_diff
            have hlogx : 0 ≤ Real.logb 2 ((x : ℝ) + 1) :=
              Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ x + 1))
            have hdir_le : C_dir ≤ max C_ih C_dir := le_max_right _ _
            dsimp only [C_dir] at hdir_le
            nlinarith
      · -- Invalid cfg (some p j = 0): vacuously true!
        refine ⟨0, fun x N _ _ gb hp_eq _ _ => ?_⟩
        exfalso; apply hvalid; intro j; rw [hp_eq j]; exact (gb.hp j.1 j.2).1
    -- Take uniform maximum over finite Cfg L G (B + 1)
    choose C_fn hC_fn using hcfg
    refine ⟨∑ c : Cfg L G (B + 1), max 0 (C_fn c), fun x N hx hdist ⟨gb⟩ => ?_⟩
    -- Build the realized cfg for (x, N, gb)
    let c : Cfg L G (B + 1) :=
      { p := fun j => ⟨gb.p j.1, Nat.lt_succ_of_le (gb.hp j.1 j.2).2⟩
        v := fun j i => decide (T^[gb.s j.1 + i.1] x % 2 = 1)
        g := fun j =>
          if hj : j.1 + 1 < B + 1 then
            let qj := (gb.e j.1 - gb.s j.1) / gb.p j.1
            ⟨gb.s (j.1 + 1) - (gb.s j.1 + qj * gb.p j.1), by
              have hdiv := Nat.div_add_mod (gb.e j.1 - gb.s j.1) (gb.p j.1)
              have hmod := Nat.mod_lt (gb.e j.1 - gb.s j.1) (gb.hp j.1 j.2).1
              have hpL := (gb.hp j.1 j.2).2
              have hgap := gb.hgap j.1 hj
              have hse := gb.hse j.1 j.2
              rw [Nat.mul_comm] at hdiv
              dsimp only [qj]
              omega⟩
          else ⟨0, by omega⟩
        u := fun j i =>
          let qj := (gb.e j.1 - gb.s j.1) / gb.p j.1
          decide (T^[gb.s j.1 + qj * gb.p j.1 + i.1] x % 2 = 1) }
    have hbound := hC_fn c x N hx hdist gb
      (fun j => rfl)
      (fun j i hi => by
        have hiL : i < L := lt_of_lt_of_le hi (gb.hp j.1 j.2).2
        simp [c, extBool, hiL])
      (fun j hj => by
        refine ⟨by simp [c, cfgG, hj], fun i hi => ?_⟩
        have hiLG : i < L + G := by
          have hg := (c.g ⟨j, by omega⟩).2
          -- wait: cfgG c j0 < L + G! Let's check!
          have hdiv := Nat.div_add_mod (gb.e j - gb.s j) (gb.p j)
          have hmod := Nat.mod_lt (gb.e j - gb.s j) (gb.hp j (by omega)).1
          have hpL := (gb.hp j (by omega)).2
          have hgap := gb.hgap j hj
          have hse := gb.hse j (by omega)
          rw [Nat.mul_comm] at hdiv
          have hval : cfgG c ⟨j, by omega⟩ = gb.s (j + 1) - (gb.s j + ((gb.e j - gb.s j) / gb.p j) * gb.p j) := by
            simp [c, cfgG, hj]
          omega
        simp [c, extBool, hiLG])
    have hC_le : C_fn c ≤ ∑ c' : Cfg L G (B + 1), max 0 (C_fn c') :=
      (le_max_right 0 (C_fn c)).trans
        (Finset.single_le_sum (fun c' _ => le_max_left 0 (C_fn c')) (Finset.mem_univ c))
    linarith

end Collatz.P.S0494Aux

open Collatz Collatz.P.S0494Aux in
theorem Collatz.P.S0494 : Collatz.S.S0494 := by
  intro L B η hη
  obtain ⟨C, hC⟩ := main_induction L η hη B 0
  refine ⟨C, fun x N hx hdist ⟨t, p, ht0, htB, hmono, hp, hper⟩ => ?_⟩
  refine hC x N hx hdist ⟨{
    s := t
    e := fun j => t (j + 1)
    p := p
    hs0 := by omega
    hse := hmono
    hp := hp
    hper := hper
    hgap := fun j _ => ⟨le_rfl, (Nat.sub_self _).le⟩
    hend0 := fun hB => by subst hB; omega
    hend := fun hB => by
      rw [show B - 1 + 1 = B by omega, htB]
      exact ⟨le_rfl, (Nat.sub_self _).le⟩
  }⟩
