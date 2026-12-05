import Collatz.Known.Tasks.T008
import Collatz.Known.Sol.T003

namespace Collatz.Loop

/-- Shift of a word. -/
def wsh (v : ℕ → ℕ) : ℕ → ℕ := fun i => v (i + 1)

/-- Rotation of the first `p` letters: `v 1, …, v (p-1), v 0`. -/
def wrot (p : ℕ) (v : ℕ → ℕ) : ℕ → ℕ := fun i => if i + 1 < p then v (i + 1) else v 0

theorem wordOnes_congr {v w : ℕ → ℕ} : ∀ p, (∀ i, i < p → v i = w i) →
    wordOnes v p = wordOnes w p := by
  intro p
  induction p with
  | zero => intro _; rfl
  | succ p ih =>
    intro h
    show wordOnes v p + v p = wordOnes w p + w p
    rw [ih (fun i hi => h i (by omega)), h p (by omega)]

theorem wordCorr_congr {v w : ℕ → ℕ} : ∀ p, (∀ i, i < p → v i = w i) →
    wordCorr v p = wordCorr w p := by
  intro p
  induction p with
  | zero => intro _; rfl
  | succ p ih =>
    intro h
    show (if v p = 1 then 3 * wordCorr v p + 2 ^ p else wordCorr v p) =
      (if w p = 1 then 3 * wordCorr w p + 2 ^ p else wordCorr w p)
    rw [ih (fun i hi => h i (by omega)), h p (by omega)]

theorem wordOnes_succ' (v : ℕ → ℕ) : ∀ k, wordOnes v (k + 1) = v 0 + wordOnes (wsh v) k := by
  intro k
  induction k with
  | zero => simp [wordOnes]
  | succ k ih =>
    show wordOnes v (k + 1) + v (k + 1) = v 0 + (wordOnes (wsh v) k + v (k + 1))
    rw [ih]; ring

theorem wordCorr_succ' (v : ℕ → ℕ) (hv : ∀ i, v i < 2) : ∀ k,
    wordCorr v (k + 1) = v 0 * 3 ^ wordOnes (wsh v) k + 2 * wordCorr (wsh v) k := by
  intro k
  induction k with
  | zero =>
    rcases (show v 0 = 0 ∨ v 0 = 1 by have := hv 0; omega) with h | h <;>
      simp [wordCorr, wordOnes, h]
  | succ k ih =>
    show (if v (k + 1) = 1 then 3 * wordCorr v (k + 1) + 2 ^ (k + 1) else wordCorr v (k + 1)) =
      v 0 * 3 ^ (wordOnes (wsh v) k + v (k + 1)) +
      2 * (if wsh v k = 1 then 3 * wordCorr (wsh v) k + 2 ^ k else wordCorr (wsh v) k)
    rw [ih]
    show _ = _ + 2 * (if v (k + 1) = 1 then _ else _)
    rcases (show v (k + 1) = 0 ∨ v (k + 1) = 1 by have := hv (k + 1); omega) with h | h
    · rw [h]; simp
    · rw [h]; simp only [if_true]; ring

theorem two_pow_succ_mod (q : ℕ) : 2 ^ (q + 1) % 2 = 0 := by
  rw [pow_succ]; simp

theorem three_pow_mod (a : ℕ) : 3 ^ a % 2 = 1 := by
  rw [Nat.pow_mod]; simp

/-- One step: a solution for `v` has parity `v 0`, and its image solves the rotated word. -/
theorem word_step (v : ℕ → ℕ) (hv : ∀ i, v i < 2) (q x : ℕ)
    (h3 : 3 ^ wordOnes v (q + 1) < 2 ^ (q + 1))
    (hx : x * (2 ^ (q + 1) - 3 ^ wordOnes v (q + 1)) = wordCorr v (q + 1)) :
    x % 2 = v 0 ∧ wordOnes (wrot (q + 1) v) (q + 1) = wordOnes v (q + 1) ∧
      T x * (2 ^ (q + 1) - 3 ^ wordOnes v (q + 1)) = wordCorr (wrot (q + 1) v) (q + 1) := by
  have hr : ∀ i, i < q → wrot (q + 1) v i = wsh v i := by
    intro i hi; simp only [wrot, wsh]; rw [if_pos (by omega)]
  have hrq : wrot (q + 1) v q = v 0 := by simp only [wrot]; rw [if_neg (by omega)]
  have eO : wordOnes (wrot (q + 1) v) (q + 1) = wordOnes (wsh v) q + v 0 := by
    show wordOnes (wrot (q + 1) v) q + wrot (q + 1) v q = _
    rw [wordOnes_congr q hr, hrq]
  have eC : wordCorr (wrot (q + 1) v) (q + 1) =
      if v 0 = 1 then 3 * wordCorr (wsh v) q + 2 ^ q else wordCorr (wsh v) q := by
    show (if wrot (q + 1) v q = 1 then 3 * wordCorr (wrot (q + 1) v) q + 2 ^ q
      else wordCorr (wrot (q + 1) v) q) = _
    rw [hrq, wordCorr_congr q hr]
  rw [eO, eC]
  rw [wordOnes_succ' v q] at h3 hx ⊢
  rw [wordCorr_succ' v hv] at hx
  have hv0 := hv 0
  generalize wordOnes (wsh v) q = o at *
  generalize wordCorr (wsh v) q = s at *
  generalize v 0 = b at *
  obtain ⟨D, hD⟩ : ∃ D, D + 3 ^ (b + o) = 2 ^ (q + 1) := ⟨_, Nat.sub_add_cancel h3.le⟩
  have hDe : 2 ^ (q + 1) - 3 ^ (b + o) = D := by omega
  rw [hDe] at hx ⊢
  have hD2 : D % 2 = 1 := by
    have := two_pow_succ_mod q; have := three_pow_mod (b + o); omega
  have hm := Nat.mul_mod x D 2
  rw [hD2] at hm
  have e2 : 2 ^ (q + 1) = 2 * 2 ^ q := by ring
  rcases (show b = 0 ∨ b = 1 by omega) with h | h <;> subst h
  · simp only [Nat.zero_mul, Nat.zero_add] at hx hD ⊢
    have hx2 : x % 2 = 0 := by omega
    refine ⟨hx2, by ring, ?_⟩
    have hT := two_T_even' hx2
    have : 2 * (T x * D) = 2 * s := by
      calc 2 * (T x * D) = (2 * T x) * D := by ring
        _ = 2 * s := by rw [hT, hx]
    simp only [show ¬ (0 = 1) from by omega, if_false]
    omega
  · simp only [Nat.one_mul] at hx
    have h3o := three_pow_mod o
    have hx2 : x % 2 = 1 := by omega
    refine ⟨hx2, by ring, ?_⟩
    have hT := two_T_odd' hx2
    have e3 : 3 ^ (1 + o) = 3 * 3 ^ o := by ring
    rw [e3] at hD
    have : 2 * (T x * D) = 2 * (3 * s + 2 ^ q) := by
      calc 2 * (T x * D) = (2 * T x) * D := by ring
        _ = 3 * (x * D) + D := by rw [hT]; ring
        _ = 2 * (3 * s + 2 ^ q) := by rw [hx]; omega
    simp only [if_true]
    omega

/-- Following the word for `p` steps makes `oddCount`/`corr` equal the word's. -/
theorem follow_word (x : ℕ) (v : ℕ → ℕ) : ∀ p, (∀ i, i < p → T^[i] x % 2 = v i) →
    oddCount T x p = wordOnes v p ∧ corr x p = wordCorr v p := by
  intro p
  induction p with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ p ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih (fun i hi => h i (by omega))
    have hp := h p (by omega)
    refine ⟨?_, ?_⟩
    · show oddCount T x p + T^[p] x % 2 = wordOnes v p + v p
      rw [h1, hp]
    · show (if T^[p] x % 2 = 1 then 3 * corr x p + 2 ^ p else corr x p) =
        (if v p = 1 then 3 * wordCorr v p + 2 ^ p else wordCorr v p)
      rw [h2, hp]

theorem word_parities (q : ℕ) : ∀ i, ∀ (v : ℕ → ℕ) (x : ℕ), (∀ j, v j < 2) →
    3 ^ wordOnes v (q + 1) < 2 ^ (q + 1) →
    x * (2 ^ (q + 1) - 3 ^ wordOnes v (q + 1)) = wordCorr v (q + 1) →
    i < q + 1 → T^[i] x % 2 = v i := by
  intro i
  induction i with
  | zero => intro v x hv h3 hx _; exact (word_step v hv q x h3 hx).1
  | succ i ih =>
    intro v x hv h3 hx hi
    obtain ⟨_, hO, hT⟩ := word_step v hv q x h3 hx
    have hv' : ∀ j, wrot (q + 1) v j < 2 := by
      intro j; simp only [wrot]; split_ifs <;> exact hv _
    rw [Function.iterate_succ_apply]
    have := ih (wrot (q + 1) v) (T x) hv' (by rw [hO]; exact h3) (by rw [hO]; exact hT)
      (by omega)
    rw [this]; simp only [wrot]; rw [if_pos (by omega)]

theorem word_part1 : ∀ (v : ℕ → ℕ) (p x : ℕ), (∀ i, v i < 2) → 3 ^ wordOnes v p < 2 ^ p →
    x * (2 ^ p - 3 ^ wordOnes v p) = wordCorr v p →
    (∀ i, i < p → T^[i] x % 2 = v i) ∧ T^[p] x = x := by
  intro v p x hv h3 hx
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := by
    rcases p with _ | q
    · simp at h3
    · exact ⟨q, rfl⟩
  have hpar := fun i hi => word_parities q i v x hv h3 hx hi
  refine ⟨hpar, ?_⟩
  obtain ⟨h1, h2⟩ := follow_word x v (q + 1) hpar
  have hA := T003_affine x (q + 1)
  rw [h1, h2, ← hx, Nat.mul_sub] at hA
  have hle : x * 3 ^ wordOnes v (q + 1) ≤ x * 2 ^ (q + 1) := Nat.mul_le_mul_left x h3.le
  have : 2 ^ (q + 1) * T^[q + 1] x = 2 ^ (q + 1) * x := by
    rw [hA, Nat.mul_comm x, Nat.mul_comm x] at *
    omega
  exact Nat.eq_of_mul_eq_mul_left (by positivity) this

theorem T008_proved : T008_statement := by
  refine ⟨word_part1, ?_⟩
  constructor
  · intro hN v p x hv h3 hx
    rcases Nat.eq_zero_or_pos x with h0 | hpos
    · omega
    · have hp : 0 < p := by
        rcases Nat.eq_zero_or_pos p with h | h
        · subst h; simp at h3
        · exact h
      rcases hN x p hpos hp (word_part1 v p x hv h3 hx).2 with h | h <;> omega
  · intro H x p hx hp hcyc
    obtain ⟨h3, heq⟩ := (T003_proved.2 x p hx hp).mp hcyc
    obtain ⟨h1, h2⟩ := follow_word x (fun i => T^[i] x % 2) p (fun i _ => rfl)
    rw [h1] at h3 heq
    rw [h2] at heq
    have := H (fun i => T^[i] x % 2) p x (fun i => Nat.mod_lt _ (by norm_num)) h3 heq
    omega

end Collatz.Loop
