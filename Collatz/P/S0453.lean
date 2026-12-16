import Collatz.S.S0453
import Collatz.Known.Sol1
import Collatz.Known.Sol.T002
import Collatz.Known.Sol.T003

/-!
# Balanced parity-word cycle exclusion (S0453)

No nontrivial Collatz cycle has a balanced (Sturmian/Christoffel-type) parity word.
Using the finite rank-collision and cycle-separation argument from `Collatz.P.S0242Aux`,
any positive periodic orbit with balanced parity windows visits `1`, and therefore lies
in the trivial cycle `{1, 2}`.
-/

namespace Collatz.P.S0453Aux
open Finset Loop

private lemma oddCount_add (n a b : ℕ) :
    oddCount T n (a + b) = oddCount T n a + oddCount T (T^[a] n) b := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [← Nat.add_assoc, oddCount, oddCount, ih, ← Function.iterate_add_apply, add_comm b a]
    omega

private lemma oddCount_congr {x y : ℕ} (k : ℕ) (h : ∀ j < k, T^[j] x % 2 = T^[j] y % 2) :
    oddCount T x k = oddCount T y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [oddCount, oddCount, ih (fun j hj => h j (by omega)), h k (by omega)]

/-- The finite balance condition concerns windows wholly contained in the first `N` steps. -/
private def Balanced (n N : ℕ) : Prop :=
  ∀ i j L : ℕ, i + L ≤ N → j + L ≤ N →
    oddCount T (T^[i] n) L ≤ oddCount T (T^[j] n) L + 1

private def count (n i L : ℕ) := oddCount T (T^[i] n) L

private def rank (n k i : ℕ) := ∑ d ∈ range k, count n i (d + 1)

private def Compatible (n k : ℕ) (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ d L : ℕ, d + L ≤ k →
    count n (i + d) L ≤ count n (j + d) L + 1

private lemma add (n i d L : ℕ) : count n i (d + L) = count n i d + count n (i + d) L := by
  unfold count
  rw [oddCount_add, add_comm i d, Function.iterate_add_apply]

private lemma from_balance {n N k : ℕ} {s : Finset ℕ} (b : Balanced n N)
    (h : ∀ i ∈ s, i + k ≤ N) : Compatible n k s := by
  intro i hi j hj d L hd
  exact b _ _ _ (by have := h i hi; omega) (by have := h j hj; omega)

section
variable {n k i j : ℕ} {s : Finset ℕ}

private lemma no_cross (h : Compatible n k s) (hi : i ∈ s) (hj : j ∈ s)
    {a b : ℕ} (ha : a ≤ k) (hb : b ≤ k)
    (x : count n i a < count n j a) (y : count n j b < count n i b) : False := by
  by_cases e : a ≤ b
  · have t := h _ hi _ hj a (b - a) (by omega)
    rw [show b = a + (b - a) by omega, add, add n i] at y
    omega
  · have t := h _ hj _ hi b (a - b) (by omega)
    rw [show a = b + (a - b) by omega, add, add n j] at x
    omega

private lemma order (h : Compatible n k s) (hi : i ∈ s) (hj : j ∈ s)
    (eq : rank n k i = rank n k j) : ∀ L, L ≤ k → count n i L = count n j L := by
  have u : (∀ d ∈ range k, count n i (d + 1) ≤ count n j (d + 1)) ∨
      (∀ d ∈ range k, count n j (d + 1) ≤ count n i (d + 1)) := by
    by_contra! a
    obtain ⟨⟨p, hp, h₁⟩, ⟨q, hq, h₂⟩⟩ := a
    exact no_cross h hi hj (mem_range.mp hq) (mem_range.mp hp) h₂ h₁
  rintro (_ | L) hL
  · rfl
  rcases u with g | g
  · exact (sum_eq_sum_iff_of_le g).mp eq L (mem_range.mpr hL)
  · exact ((sum_eq_sum_iff_of_le g).mp eq.symm L (mem_range.mpr hL)).symm

private lemma mod_rank (h : Compatible n k s) (hi : i ∈ s) (hj : j ∈ s)
    (eq : rank n k i = rank n k j) : T^[i] n % 2 ^ k = T^[j] n % 2 ^ k := by
  apply (T002_part1 ..).mp
  intro d hd
  have a := order h hi hj eq d hd.le
  have b := order h hi hj eq (d + 1) hd
  unfold count at a b
  rw [oddCount, oddCount, a] at b
  exact Nat.add_left_cancel b

private lemma width (h : Compatible n k s) (hi : i ∈ s) (hj : j ∈ s) :
    rank n k i ≤ rank n k j + k := by
  have p (d) (hd : d ∈ range k) : count n i (d + 1) ≤ count n j (d + 1) + 1 := by
    simpa using h _ hi _ hj 0 (d + 1) (by have := mem_range.mp hd; omega)
  simpa [rank, sum_add_distrib] using sum_le_sum p

private theorem collision (h : Compatible n k s) (c : k + 1 < s.card) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ T^[i] n % 2 ^ k = T^[j] n % 2 ^ k := by
  obtain ⟨a, ha, hm⟩ := exists_min_image s (rank n k) (card_pos.mp (by omega))
  let t := Icc (rank n k a) (rank n k a + k)
  have lt : t.card < s.card := by unfold t; rw [Nat.card_Icc]; omega
  have p : Set.MapsTo (rank n k) (s : Set ℕ) (t : Set ℕ) :=
    fun _ hi => mem_Icc.mpr ⟨hm _ hi, width h hi ha⟩
  obtain ⟨x, hx, y, hy, ne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to lt p
  have m := mod_rank h hx hy e
  exact if u : x < y then ⟨x, hx, y, hy, u, m⟩ else ⟨y, hy, x, hx, by omega, m.symm⟩

end

private lemma iter_pos_aux {n : ℕ} (hn : 0 < n) : ∀ k : ℕ, 0 < T^[k] n
  | 0 => hn
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := iter_pos_aux hn k
    rw [T]; split <;> omega

private lemma shift_period {x p : ℕ} (h : T^[p] x = x) (i : ℕ) :
    T^[p] (T^[i] x) = T^[i] x ∧ oddCount T (T^[i] x) p = oddCount T x p := by
  constructor
  · rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, h]
  · have a := oddCount_add x p i
    rw [h, add_comm p, oddCount_add x i] at a
    omega

private lemma gap {a p : ℕ} (hp : 3 ≤ p) (lt : 3 ^ a < 2 ^ p) : 3 ^ a + 2 ≤ 2 ^ p := by
  have m : 3 ^ a % 8 = 1 ∨ 3 ^ a % 8 = 3 := by
    induction a with
    | zero => decide
    | succ a ih => rw [pow_succ]; omega
  have r : 8 ∣ 2 ^ p := pow_dvd_pow 2 hp
  omega

private lemma two_error (x : ℕ) : (oddCount T x 2) ^ 2 ≤ corr x 2 ∧
    corr x 2 ≤ (oddCount T x 2) ^ 2 + 1 := by
  rcases Nat.mod_two_eq_zero_or_one x with a | a <;>
    rcases Nat.mod_two_eq_zero_or_one (T x) with b | b <;>
    norm_num [corr, oddCount, a, b]

private lemma suffix_gap {x y k d : ℕ} (hx : T^[k + d] x = x) (hy : T^[k + d] y = y)
    (hxy : x < y) (eq : oddCount T x (k + d) = oddCount T y (k + d))
    (m : x % 2 ^ k = y % 2 ^ k) :
    oddCount T (T^[k] x) d = oddCount T (T^[k] y) d ∧
      ∃ q : ℕ, 0 < q ∧ 2 ^ (k + d) * q + corr (T^[k] x) d =
        3 ^ oddCount T x (k + d) * q + corr (T^[k] y) d := by
  have e := oddCount_congr k ((T002_part1 k x y).mpr m)
  have b : oddCount T (T^[k] x) d = oddCount T (T^[k] y) d := by
    rw [oddCount_add, oddCount_add y, e] at eq
    omega
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hxy.le).mp (show x ≡ y [MOD 2 ^ k] from m)
  have pos : 0 < q := by by_contra! t; rw [show q = 0 by omega, mul_zero] at hq; omega
  have z : y = x + 2 ^ k * q := by omega
  have f : T^[k] y = T^[k] x + 3 ^ oddCount T x k * q := by rw [z, iter_add_pow]
  have i := T003_affine (T^[k] x) d
  have j := T003_affine (T^[k] y) d
  rw [← Function.iterate_add_apply, add_comm d, hx] at i
  rw [← Function.iterate_add_apply, add_comm d, hy, ← b] at j
  refine ⟨b, q, pos, ?_⟩
  rw [oddCount_add, pow_add, pow_add]
  rw [f] at j ⊢
  rw [z] at j
  linarith only [i, j]

private theorem separate {x y k : ℕ} (pos : 0 < x) (hp : 0 < k)
    (hx : T^[k + 2] x = x) (hy : T^[k + 2] y = y) (hxy : x < y)
    (eq : oddCount T x (k + 2) = oddCount T y (k + 2)) :
    x % 2 ^ k ≠ y % 2 ^ k := by
  intro m
  obtain ⟨e, q, hq, t⟩ := suffix_gap hx hy hxy eq m
  have a := (two_error (T^[k] x)).1
  have b := (two_error (T^[k] y)).2
  rw [← e] at b
  have r := gap (by omega : 3 ≤ k + 2) (((T003_proved.2 x (k + 2) pos (by omega)).mp hx).1)
  have v := Nat.mul_le_mul_right q r
  rw [add_mul] at v
  omega

private lemma short_cycle {x p : ℕ} (pos : 0 < x) (hp : 0 < p) (ub : p ≤ 2)
    (h : T^[p] x = x) : ∃ j : ℕ, j < p ∧ T^[j] x = 1 := by
  rcases show p = 1 ∨ p = 2 by omega with rfl | rfl
  · change T x = x at h
    rw [T] at h
    split at h <;> omega
  · change T (T x) = x at h
    have a : x = 1 ∨ T x = 1 := by
      have step (n : ℕ) : 2 * T n = n ∨ 2 * T n = 3 * n + 1 := by rw [T]; split <;> omega
      have t := step (T x)
      rw [h] at t
      have := step x
      omega
    rcases a with a | a
    · exact ⟨0, by decide, a⟩
    · exact ⟨1, by decide, a⟩

theorem cycle {x p : ℕ} (pos : 0 < x) (hp : 0 < p) (h : T^[p] x = x)
    (b : Balanced x (2 * p)) : ∃ j : ℕ, j < p ∧ T^[j] x = 1 := by
  let q := Function.minimalPeriod T x
  have h' : Function.IsPeriodicPt T p x := h
  have hq : 0 < q := h'.minimalPeriod_pos hp
  have ub : q ≤ p := h'.minimalPeriod_le hp
  have c : T^[q] x = x := Function.iterate_minimalPeriod
  by_cases u : q ≤ 2
  · obtain ⟨j, hj, e⟩ := short_cycle pos hq u c
    exact ⟨j, by omega, e⟩
  let k := q - 2
  have ek : q = k + 2 := by unfold k; omega
  have a : Compatible x k (range q) :=
    from_balance b (by intro i hi; have := mem_range.mp hi; omega)
  obtain ⟨i, hi, j, hj, hij, m⟩ := collision a (by rw [card_range]; omega)
  have jlt := mem_range.mp hj
  have ne : T^[i] x ≠ T^[j] x := by
    intro e
    have t : Function.IsPeriodicPt T (q - j + i) x := by
      change T^[q - j + i] x = x
      rw [Function.iterate_add_apply, e, ← Function.iterate_add_apply, show q - j + j = q by omega, c]
    have z : q ≤ q - j + i := t.minimalPeriod_le (by omega)
    omega
  obtain ⟨c₁, r₁⟩ := shift_period c i
  obtain ⟨c₂, r₂⟩ := shift_period c j
  rw [ek] at c₁ r₁ c₂ r₂
  rcases lt_or_gt_of_ne ne with t | t
  · exact (separate (iter_pos_aux pos i) (by omega) c₁ c₂ t (r₁.trans r₂.symm) m).elim
  · exact (separate (iter_pos_aux pos j) (by omega) c₂ c₁ t (r₂.trans r₁.symm) m.symm).elim

lemma iter_one (k : ℕ) : T^[k] 1 = 1 ∨ T^[k] 1 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h
    · rw [h]; right; decide
    · rw [h]; left; decide

end Collatz.P.S0453Aux

theorem Collatz.P.S0453 : Collatz.S.S0453 := by
  intro n p hn hp hper hbal
  obtain ⟨j, hj, h1⟩ := Collatz.P.S0453Aux.cycle hn hp hper (fun i j L _ _ => hbal i j L)
  have hback : T^[p - j] 1 = n := by
    rw [← h1, ← Function.iterate_add_apply, show p - j + j = p by omega, hper]
  rw [← hback]
  exact Collatz.P.S0453Aux.iter_one (p - j)
