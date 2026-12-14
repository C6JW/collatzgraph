import Collatz.S.S0326
import Collatz.P.S0035
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Height-uniform effective m-cycle bound over all `3x+d` worlds

We generalize the `d = 1` proof (`S0109` via `S0114`, `S0108`, `S0035`, `S0121`)
to `T3d d` for any odd `d`:
1. Hercher telescoping for `T3d d`: rotating to the cycle minimum `y`, we get
   `2^K ≤ (y + d)^(2^m)`.
2. Period bound: `2^p ≤ (4*d)^K`, so `p ≤ K * (Nat.log 2 d + 2)`.
3. Rhin's bound (`Collatz.P.S0035`): `2^p * y^K ≤ (3*y + d)^K` and `3^K < 2^p`
   yield `p^(-133/10) ≤ p * log 2 - K * log 3 ≤ K * d / y`, hence `y ≤ d * p^15`.
4. Combining (1)-(3) gives `K ≤ (2^16)^m * (Nat.log 2 d + 1)`.
-/

namespace Collatz.P.S0326Aux

open Collatz.D Finset

private def sw (d n k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => (T3d d)^[i] n % 2 = 0 ∧ (T3d d)^[i + 1] n % 2 = 1)).card

private theorem xadd (d n i j : ℕ) : (T3d d)^[i + j] n = (T3d d)^[j] ((T3d d)^[i] n) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

private theorem two_T3d_even {d x : ℕ} (hx : x % 2 = 0) : 2 * T3d d x = x := by
  simp [T3d, hx]; omega

private theorem two_T3d_odd {d x : ℕ} (hd : d % 2 = 1) (hx : x % 2 = 1) :
    2 * T3d d x = 3 * x + d := by
  simp [T3d, hx]; omega

private theorem odd_step_add {d x : ℕ} (hd : d % 2 = 1) (hx : x % 2 = 1) :
    2 * (T3d d x + d) = 3 * (x + d) := by
  have h := two_T3d_odd hd hx; omega

private theorem iter_pos {d x : ℕ} (hd : d % 2 = 1) (hx : 0 < x) :
    ∀ k, 0 < (T3d d)^[k] x := by
  intro k
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : (T3d d)^[k] x % 2 = 0
    · have := two_T3d_even (d := d) h; omega
    · have := two_T3d_odd hd (show (T3d d)^[k] x % 2 = 1 by omega); omega

private theorem iter_period {d x p : ℕ} (h : (T3d d)^[p] x = x) :
    ∀ k, (T3d d)^[p * k] x = x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, h, ih]

private theorem oddCount_add (d x i j : ℕ) :
    oddCount (T3d d) x (i + j) = oddCount (T3d d) x i + oddCount (T3d d) ((T3d d)^[i] x) j := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    rw [Nat.add_succ, oddCount, oddCount, ih, xadd]
    omega

private theorem sum_range_shift_of_periodic (g : ℕ → ℕ) {p : ℕ}
    (hg : ∀ i, g (i + p) = g i) : ∀ r, ∑ i ∈ range p, g (r + i) = ∑ i ∈ range p, g i := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← ih]
    rcases Nat.eq_zero_or_pos p with hp | hp
    · simp [hp]
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [sum_range_succ, sum_range_succ']
    have hidx (i : ℕ) : r + 1 + i = r + (i + 1) := by omega
    simp only [hidx, hg, Nat.add_zero]

private theorem sw_rotate {d x p : ℕ} (h : (T3d d)^[p] x = x) (r : ℕ) :
    sw d ((T3d d)^[r] x) p = sw d x p := by
  let g : ℕ → ℕ := fun i => if (T3d d)^[i] x % 2 = 0 ∧ (T3d d)^[i + 1] x % 2 = 1 then 1 else 0
  have step (i : ℕ) : (T3d d)^[i + p] x = (T3d d)^[i] x := by rw [Function.iterate_add_apply, h]
  have hg (i : ℕ) : g (i + p) = g i := by
    have hnext : (T3d d)^[i + p + 1] x = (T3d d)^[i + 1] x := by
      rw [show i + p + 1 = (i + 1) + p by omega, step]
    simp only [g, hnext, step]
  have hs := sum_range_shift_of_periodic g hg r
  unfold sw
  rw [Finset.card_filter, Finset.card_filter]
  convert hs using 1
  apply Finset.sum_congr rfl
  intro i _
  have hfirst : (T3d d)^[r + i] x = (T3d d)^[i] ((T3d d)^[r] x) := xadd d x r i
  have hnext : (T3d d)^[r + i + 1] x = (T3d d)^[i + 1] ((T3d d)^[r] x) := by
    rw [show r + i + 1 = r + (i + 1) by omega, xadd]
  simp only [g, hfirst, hnext]

private theorem sw_mono (d n : ℕ) {i k : ℕ} (h : i ≤ k) : sw d n i ≤ sw d n k :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private theorem sw_succ (d n i : ℕ) (he : (T3d d)^[i] n % 2 = 0)
    (ho : (T3d d)^[i + 1] n % 2 = 1) : sw d n (i + 1) = sw d n i + 1 := by
  have hrange : Finset.range (i + 1) = insert i (Finset.range i) := by
    apply Finset.ext; intro j; simp only [Finset.mem_range, Finset.mem_insert]; omega
  unfold sw
  rw [hrange, Finset.filter_insert, ite_eq_left ⟨he, ho⟩]
  rw [Finset.card_insert_of_notMem]
  intro hm
  exact Nat.lt_irrefl i (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)

/-! ### Part 1: Hercher telescoping for `T3d d` -/

private theorem growth {d : ℕ} (hd : d % 2 = 1) (n k : ℕ) :
    (T3d d)^[k] n + d ≤ (n + d) * 2 ^ oddCount (T3d d) n k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [oddCount, Function.iterate_succ_apply']
    have hp : (T3d d)^[k] n % 2 = 0 ∨ (T3d d)^[k] n % 2 = 1 := by omega
    rcases hp with h | h
    · rw [h, Nat.add_zero]
      have := two_T3d_even (d := d) h
      exact Nat.le_trans (by omega) ih
    · rw [h, Nat.pow_succ, ← Nat.mul_assoc]
      have := odd_step_add hd h
      exact Nat.le_trans (by omega) (Nat.mul_le_mul_right 2 ih)

private theorem run_pow {d : ℕ} (hd : d % 2 = 1) (n r : ℕ)
    (ho : ∀ j < r, (T3d d)^[j] n % 2 = 1) :
    2 ^ r * ((T3d d)^[r] n + d) = 3 ^ r * (n + d) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have he := ih (fun j hj => ho j (by omega))
    have hs := odd_step_add hd (ho r (by omega))
    rw [Function.iterate_succ_apply', Nat.pow_succ, Nat.pow_succ]
    calc
      _ = 2 ^ r * (2 * (T3d d ((T3d d)^[r] n) + d)) := by ac_rfl
      _ = 3 * (2 ^ r * ((T3d d)^[r] n + d)) := by rw [hs]; ac_rfl
      _ = _ := by rw [he]; ac_rfl

private theorem run_bound {d : ℕ} (hd : d % 2 = 1) (n r : ℕ)
    (ho : ∀ j < r, (T3d d)^[j] n % 2 = 1) :
    2 ^ r ≤ n + d := by
  have hdiv : 2 ^ r ∣ 3 ^ r * (n + d) := ⟨(T3d d)^[r] n + d, (run_pow hd n r ho).symm⟩
  have hcop : Nat.Coprime (2 ^ r) (3 ^ r) :=
    Nat.Coprime.pow r r (by decide : Nat.Coprime 2 3)
  exact Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_left hdiv)

private theorem odd_suffix_count (d n i r : ℕ)
    (ho : ∀ j < r, (T3d d)^[i + j] n % 2 = 1) :
    oddCount (T3d d) n (i + r) = oddCount (T3d d) n i + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ, oddCount, ho r (by omega), ih (fun j hj => ho j (by omega))]
    omega

private theorem suffix_cut (d n k : ℕ) (hk : (T3d d)^[k] n % 2 = 1) :
    ∃ i ≤ k, (∀ j, i ≤ j → j ≤ k → (T3d d)^[j] n % 2 = 1) ∧
      (0 < i → (T3d d)^[i - 1] n % 2 = 0) := by
  classical
  let P (i : ℕ) := ∀ j, i ≤ j → j ≤ k → (T3d d)^[j] n % 2 = 1
  have hPk : P k := by intro j h₁ h₂; rwa [Nat.le_antisymm h₂ h₁]
  have hex : ∃ i, P i := ⟨k, hPk⟩
  let i := Nat.find hex
  have hi : P i := Nat.find_spec hex
  refine ⟨i, Nat.find_min' hex hPk, hi, ?_⟩
  intro hip
  by_cases he : (T3d d)^[i - 1] n % 2 = 0
  · exact he
  exfalso
  have ho : (T3d d)^[i - 1] n % 2 = 1 := by omega
  have hp : P (i - 1) := by
    intro j hj₁ hj₂
    by_cases hj : i ≤ j
    · exact hi j hj hj₂
    · rwa [show j = i - 1 by omega]
  exact (Nat.not_lt.mpr (Nat.find_min' hex hp)) (by change i - 1 < i; omega)

private theorem exp_mono {d : ℕ} (hd : d % 2 = 1) (n : ℕ) {u v : ℕ} (h : u ≤ v) :
    (n + d) ^ (2 ^ u) ≤ (n + d) ^ (2 ^ v) :=
  Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) h)

private theorem budget {d : ℕ} (hd : d % 2 = 1) (n k : ℕ) :
    (n + d) * 2 ^ oddCount (T3d d) n k ≤ (n + d) ^ (2 ^ (sw d n k + 1)) := by
  induction k using Nat.strong_induction_on with
  | _ p ih =>
    cases p with
    | zero =>
      simp only [oddCount, Nat.pow_zero, Nat.mul_one]
      exact Nat.le_trans (show n + d ≤ (n + d) ^ 2 by
          rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left _ (by omega))
        (exp_mono hd n (show 1 ≤ sw d n 0 + 1 by omega))
    | succ k =>
      by_cases he : (T3d d)^[k] n % 2 = 0
      · rw [oddCount, he, Nat.add_zero]
        exact Nat.le_trans (ih k (by omega))
          (exp_mono hd n (Nat.add_le_add_right (sw_mono d n (by omega : k ≤ k + 1)) 1))
      · have hk : (T3d d)^[k] n % 2 = 1 := by omega
        obtain ⟨i, hik, hall, hprev⟩ := suffix_cut d n k hk
        let r := k + 1 - i
        have hir : i + r = k + 1 := by dsimp [r]; omega
        have hor : ∀ j < r, (T3d d)^[i + j] n % 2 = 1 := fun j hj => hall (i + j) (by omega) (by omega)
        have hcount := odd_suffix_count d n i r hor
        rw [hir] at hcount
        rw [hcount, Nat.pow_add]
        have hr := run_bound hd ((T3d d)^[i] n) r (fun j hj => by rw [← xadd]; exact hor j hj)
        have hsq : (n + d) * (2 ^ oddCount (T3d d) n i * 2 ^ r) ≤
            ((n + d) * 2 ^ oddCount (T3d d) n i) ^ 2 := calc
          _ ≤ (n + d) * (2 ^ oddCount (T3d d) n i * ((n + d) * 2 ^ oddCount (T3d d) n i)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_trans hr (growth hd n i)))
          _ = _ := by rw [Nat.pow_two]; ac_rfl
        apply Nat.le_trans hsq
        cases i with
        | zero =>
          simp only [oddCount, Nat.pow_zero, Nat.mul_one]
          exact exp_mono hd n (show 1 ≤ sw d n (k + 1) + 1 by omega)
        | succ s =>
          have hs : (T3d d)^[s] n % 2 = 0 := by simpa using hprev (by omega : 0 < s + 1)
          have hswitch := sw_succ d n s hs (hall (s + 1) (Nat.le_refl _) hik)
          have hms := sw_mono d n (by omega : s + 1 ≤ k + 1)
          rw [hswitch] at hms
          rw [oddCount, hs, Nat.add_zero]
          calc
            _ ≤ ((n + d) ^ (2 ^ (sw d n s + 1))) ^ 2 := Nat.pow_le_pow_left (ih s (by omega)) 2
            _ = (n + d) ^ (2 ^ (sw d n s + 1 + 1)) := by
              rw [← Nat.pow_mul, Nat.pow_succ 2 (sw d n s + 1)]
            _ ≤ _ := exp_mono hd n (by omega)

/-! ### Part 2: Product inequalities along a `T3d d` orbit -/

private theorem orbit_prod_lower {d y : ℕ} (hd : d % 2 = 1) :
    ∀ k, 3 ^ oddCount (T3d d) y k * y ≤ 2 ^ k * (T3d d)^[k] y ∧
      (0 < oddCount (T3d d) y k → 3 ^ oddCount (T3d d) y k * y < 2 ^ k * (T3d d)^[k] y) := by
  intro k
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [oddCount, Function.iterate_succ_apply', Nat.pow_succ]
    by_cases h : (T3d d)^[k] y % 2 = 0
    · rw [h, Nat.add_zero]
      have hs := two_T3d_even (d := d) h
      have heq : 2 ^ k * 2 * T3d d ((T3d d)^[k] y) = 2 ^ k * (T3d d)^[k] y := by
        calc 2 ^ k * 2 * T3d d ((T3d d)^[k] y)
            = 2 ^ k * (2 * T3d d ((T3d d)^[k] y)) := by ring
          _ = 2 ^ k * (T3d d)^[k] y := by rw [hs]
      rw [heq]; exact ih
    · have ho : (T3d d)^[k] y % 2 = 1 := by omega
      rw [ho, Nat.pow_succ]
      have hs := two_T3d_odd hd ho
      have hpos : 0 < 2 ^ k := by positivity
      have hmul : 3 * (2 ^ k * (T3d d)^[k] y) < 2 ^ k * 2 * T3d d ((T3d d)^[k] y) := by
        have hstep : 3 * (T3d d)^[k] y < 2 * T3d d ((T3d d)^[k] y) := by omega
        calc 3 * (2 ^ k * (T3d d)^[k] y)
            = 2 ^ k * (3 * (T3d d)^[k] y) := by ring
          _ < 2 ^ k * (2 * T3d d ((T3d d)^[k] y)) := Nat.mul_lt_mul_of_pos_left hstep hpos
          _ = 2 ^ k * 2 * T3d d ((T3d d)^[k] y) := by ring
      have hlt : 3 ^ oddCount (T3d d) y k * 3 * y < 2 ^ k * 2 * T3d d ((T3d d)^[k] y) := by
        calc 3 ^ oddCount (T3d d) y k * 3 * y
            = 3 * (3 ^ oddCount (T3d d) y k * y) := by ring
          _ ≤ 3 * (2 ^ k * (T3d d)^[k] y) := Nat.mul_le_mul_left 3 ih.1
          _ < 2 ^ k * 2 * T3d d ((T3d d)^[k] y) := hmul
      exact ⟨hlt.le, fun _ => hlt⟩

private theorem orbit_prod_upper {d y : ℕ} (hd : d % 2 = 1) (hmin : ∀ i, y ≤ (T3d d)^[i] y) :
    ∀ k, 2 ^ k * (T3d d)^[k] y * y ^ oddCount (T3d d) y k ≤
      (3 * y + d) ^ oddCount (T3d d) y k * y := by
  intro k
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [oddCount, Function.iterate_succ_apply', Nat.pow_succ]
    by_cases h : (T3d d)^[k] y % 2 = 0
    · rw [h, Nat.add_zero]
      have hs := two_T3d_even (d := d) h
      have heq : 2 ^ k * 2 * T3d d ((T3d d)^[k] y) = 2 ^ k * (T3d d)^[k] y := by
        calc 2 ^ k * 2 * T3d d ((T3d d)^[k] y)
            = 2 ^ k * (2 * T3d d ((T3d d)^[k] y)) := by ring
          _ = 2 ^ k * (T3d d)^[k] y := by rw [hs]
      rw [heq]; exact ih
    · have ho : (T3d d)^[k] y % 2 = 1 := by omega
      rw [ho, Nat.pow_succ, Nat.pow_succ]
      have hs := two_T3d_odd hd ho
      have hle : y ≤ (T3d d)^[k] y := hmin k
      have hstep : 2 * T3d d ((T3d d)^[k] y) * y ≤ (3 * y + d) * (T3d d)^[k] y := by
        rw [hs]
        have hdy : d * y ≤ d * (T3d d)^[k] y := Nat.mul_le_mul_left d hle
        nlinarith
      calc 2 ^ k * 2 * T3d d ((T3d d)^[k] y) * (y ^ oddCount (T3d d) y k * y)
          = 2 ^ k * (2 * T3d d ((T3d d)^[k] y) * y) * y ^ oddCount (T3d d) y k := by ring
        _ ≤ 2 ^ k * ((3 * y + d) * (T3d d)^[k] y) * y ^ oddCount (T3d d) y k := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hstep)
        _ = (3 * y + d) * (2 ^ k * (T3d d)^[k] y * y ^ oddCount (T3d d) y k) := by ring
        _ ≤ (3 * y + d) * ((3 * y + d) ^ oddCount (T3d d) y k * y) :=
            Nat.mul_le_mul_left _ ih
        _ = (3 * y + d) ^ oddCount (T3d d) y k * (3 * y + d) * y := by ring

private theorem orbit_period_upper {d y : ℕ} (hd : d % 2 = 1) (hy : 0 < y) :
    ∀ k, 2 ^ k * (T3d d)^[k] y ≤ (4 * d) ^ oddCount (T3d d) y k * y := by
  intro k
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [oddCount, Function.iterate_succ_apply', Nat.pow_succ]
    by_cases h : (T3d d)^[k] y % 2 = 0
    · rw [h, Nat.add_zero]
      have hs := two_T3d_even (d := d) h
      have heq : 2 ^ k * 2 * T3d d ((T3d d)^[k] y) = 2 ^ k * (T3d d)^[k] y := by
        calc 2 ^ k * 2 * T3d d ((T3d d)^[k] y)
            = 2 ^ k * (2 * T3d d ((T3d d)^[k] y)) := by ring
          _ = 2 ^ k * (T3d d)^[k] y := by rw [hs]
      rw [heq]; exact ih
    · have ho : (T3d d)^[k] y % 2 = 1 := by omega
      rw [ho, Nat.pow_succ]
      have hs := two_T3d_odd hd ho
      have hpos : 1 ≤ (T3d d)^[k] y := iter_pos hd hy k
      have hstep : 2 * T3d d ((T3d d)^[k] y) ≤ 4 * d * (T3d d)^[k] y := by
        rw [hs]
        have hd1 : 1 ≤ d := by omega
        nlinarith
      calc 2 ^ k * 2 * T3d d ((T3d d)^[k] y)
          = 2 ^ k * (2 * T3d d ((T3d d)^[k] y)) := by ring
        _ ≤ 2 ^ k * (4 * d * (T3d d)^[k] y) := Nat.mul_le_mul_left _ hstep
        _ = 4 * d * (2 ^ k * (T3d d)^[k] y) := by ring
        _ ≤ 4 * d * ((4 * d) ^ oddCount (T3d d) y k * y) := Nat.mul_le_mul_left _ ih
        _ = (4 * d) ^ oddCount (T3d d) y k * (4 * d) * y := by ring

/-! ### Part 3: Rhin dip bound and final height arithmetic -/

private theorem rhin_dip_bound {d y p K : ℕ} (hd : 0 < d) (hy : 0 < y) (hK : 0 < K)
    (hgap : 3 ^ K < 2 ^ p) (hprod : 2 ^ p * y ^ K ≤ (3 * y + d) ^ K) :
    y ≤ d * p ^ 15 := by
  have hKp : K < p := by
    by_contra! h
    have h1 : 2 ^ p ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) h
    have h2 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by decide) K
    omega
  have hp2 : 2 ≤ p := by omega
  have hmax : max |(p : ℤ)| |(-(K : ℤ))| = (p : ℤ) := by
    rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact max_eq_left (by exact_mod_cast hKp.le)
  have hrhin := Collatz.P.S0035 0 (p : ℤ) (-(K : ℤ)) (by rw [hmax]; exact_mod_cast hp2)
  rw [hmax] at hrhin
  have hpos_lin : 0 < (p : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    have h1 : (3 : ℝ) ^ K < (2 : ℝ) ^ p := by exact_mod_cast hgap
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at h2
    linarith
  have hlow : ((p : ℝ) ^ (-(133 / 10 : ℝ))) ≤ (p : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    push_cast at hrhin
    rw [show (0 : ℝ) + (p : ℝ) * Real.log 2 + -(K : ℝ) * Real.log 3 =
        (p : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 by ring, abs_of_pos hpos_lin] at hrhin
    exact hrhin
  have hup : (p : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 ≤ (K : ℝ) * (d : ℝ) / (y : ℝ) := by
    have hpR : (2 : ℝ) ^ p * (y : ℝ) ^ K ≤ (3 * (y : ℝ) + (d : ℝ)) ^ K := by
      exact_mod_cast hprod
    have hlog := Real.log_le_log (by positivity) hpR
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    have h3y : (3 * (y : ℝ) + (d : ℝ)) = (3 * (y : ℝ)) * (1 + (d : ℝ) / (3 * (y : ℝ))) := by
      field_simp
    rw [h3y, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)] at hlog
    have hlog1 : Real.log (1 + (d : ℝ) / (3 * (y : ℝ))) ≤ (d : ℝ) / (3 * (y : ℝ)) := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + (d : ℝ) / (3 * (y : ℝ)) by positivity)
      linarith
    have hKnonneg : 0 ≤ (K : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlog1 hKnonneg
    have hdiv3 : (K : ℝ) * ((d : ℝ) / (3 * (y : ℝ))) ≤ (K : ℝ) * (d : ℝ) / (y : ℝ) := by
      have : (K : ℝ) * ((d : ℝ) / (3 * (y : ℝ))) = ((K : ℝ) * (d : ℝ) / (y : ℝ)) / 3 := by ring
      rw [this]
      have : 0 ≤ (K : ℝ) * (d : ℝ) / (y : ℝ) := by positivity
      linarith
    linarith
  have hcomb : (p : ℝ) ^ (-(133 / 10 : ℝ)) ≤ (p : ℝ) * (d : ℝ) / (y : ℝ) := by
    have hKpR : (K : ℝ) ≤ (p : ℝ) := by exact_mod_cast hKp.le
    have hdy : 0 ≤ (d : ℝ) / (y : ℝ) := by positivity
    calc (p : ℝ) ^ (-(133 / 10 : ℝ))
        ≤ (K : ℝ) * (d : ℝ) / (y : ℝ) := hlow.trans hup
      _ = (K : ℝ) * ((d : ℝ) / (y : ℝ)) := by ring
      _ ≤ (p : ℝ) * ((d : ℝ) / (y : ℝ)) := mul_le_mul_of_nonneg_right hKpR hdy
      _ = (p : ℝ) * (d : ℝ) / (y : ℝ) := by ring
  have hyR : (y : ℝ) ≤ (d : ℝ) * (p : ℝ) ^ (15 : ℕ) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hy_pos : (0 : ℝ) < (y : ℝ) := by positivity
    have h1 : (y : ℝ) * (p : ℝ) ^ (-(133 / 10 : ℝ)) ≤ (p : ℝ) * (d : ℝ) := by
      rwa [le_div_iff₀ hy_pos, mul_comm] at hcomb
    have h2 : (y : ℝ) ≤ (p : ℝ) * (d : ℝ) * (p : ℝ) ^ (133 / 10 : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp_pos.le (133 / 10 : ℝ))
      rw [mul_assoc, ← Real.rpow_add hp_pos] at this
      simpa using this
    have h3 : (p : ℝ) * (p : ℝ) ^ (133 / 10 : ℝ) ≤ (p : ℝ) ^ (15 : ℕ) := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
      calc (p : ℝ) * (p : ℝ) ^ (133 / 10 : ℝ)
          = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (133 / 10 : ℝ) := by rw [Real.rpow_one]
        _ = (p : ℝ) ^ ((1 : ℝ) + 133 / 10) := (Real.rpow_add hp_pos _ _).symm
        _ ≤ (p : ℝ) ^ (15 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
        _ = (p : ℝ) ^ (15 : ℕ) := Real.rpow_natCast (p : ℝ) 15
    calc (y : ℝ)
        ≤ (d : ℝ) * ((p : ℝ) * (p : ℝ) ^ (133 / 10 : ℝ)) := by linarith
      _ ≤ (d : ℝ) * (p : ℝ) ^ (15 : ℕ) := mul_le_mul_of_nonneg_left h3 (by positivity)
  exact_mod_cast hyR

private theorem height_bound {d K p y m : ℕ} (hd : 0 < d) (hm : 0 < m) (hK : 0 < K)
    (hp_pos : 0 < p) (hp : p ≤ K * (Nat.log 2 d + 3)) (hy : y ≤ d * p ^ 15)
    (ht : 2 ^ K ≤ (y + d) ^ (2 ^ m)) :
    K ≤ (2 ^ 16) ^ m * (Nat.log 2 d + 1) := by
  let L := Nat.log 2 d + 1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hd_lt : d < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) d
  have hL_lt : L < 2 ^ L := Nat.lt_two_pow_self
  let b := Nat.log 2 K
  have hKlo : 2 ^ b ≤ K := Nat.pow_log_le_self 2 (by omega)
  have hKhi : K < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) K
  have hp_le : p ≤ 4 * K * L := by
    have : Nat.log 2 d + 3 ≤ 4 * L := by dsimp [L]; omega
    calc p ≤ K * (Nat.log 2 d + 3) := hp
      _ ≤ K * (4 * L) := Nat.mul_le_mul_left K this
      _ = 4 * K * L := by ring
  have hp_pow : p ≤ 2 ^ (b + L + 3) := by
    calc p ≤ 4 * K * L := hp_le
      _ ≤ 4 * 2 ^ (b + 1) * 2 ^ L := by
          exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) hKhi.le) hL_lt.le
      _ = 2 ^ (b + L + 3) := by
          rw [show 4 = 2 ^ 2 by decide, ← pow_add, ← pow_add]
          congr 1; omega
  have hyd : y + d ≤ 2 ^ (15 * b + 16 * L + 46) := by
    have h1 : y + d ≤ 2 * d * p ^ 15 := by
      have hp1 : 1 ≤ p ^ 15 := Nat.one_le_pow 15 p hp_pos
      nlinarith
    calc y + d ≤ 2 * d * p ^ 15 := h1
      _ ≤ 2 * 2 ^ L * (2 ^ (b + L + 3)) ^ 15 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd_lt.le) (Nat.pow_le_pow_left hp_pow 15)
      _ = 2 ^ (15 * b + 16 * L + 46) := by
          have h2L : 2 * 2 ^ L = 2 ^ (L + 1) := by rw [Nat.mul_comm, ← pow_succ]
          rw [← pow_mul, h2L, ← pow_add]
          congr 1; omega
  have ht' : 2 ^ K ≤ 2 ^ ((15 * b + 16 * L + 46) * 2 ^ m) := by
    calc 2 ^ K ≤ (y + d) ^ (2 ^ m) := ht
      _ ≤ (2 ^ (15 * b + 16 * L + 46)) ^ (2 ^ m) := Nat.pow_le_pow_left hyd _
      _ = 2 ^ ((15 * b + 16 * L + 46) * 2 ^ m) := (pow_mul _ _ _).symm
  have hex : K ≤ (15 * b + 62 * L) * 2 ^ m := by
    have h0 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ht'
    have h1 : 15 * b + 16 * L + 46 ≤ 15 * b + 62 * L := by omega
    exact h0.trans (Nat.mul_le_mul_right _ h1)
  by_contra! hbig
  -- K > 2^(16*m) * L
  have hKbig : 2 ^ (16 * m) * L < K := by rwa [← pow_mul] at hbig
  -- First term: 2 * (62 * L * 2^m) < K
  have hterm1 : 124 * L * 2 ^ m < K := by
    have hpow : 124 * 2 ^ m ≤ 2 ^ (16 * m) := by
      calc 124 * 2 ^ m ≤ 2 ^ 7 * 2 ^ m := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ (7 + m) := (pow_add 2 7 m).symm
        _ ≤ 2 ^ (16 * m) := Nat.pow_le_pow_right (by decide) (by omega)
    calc 124 * L * 2 ^ m = (124 * 2 ^ m) * L := by ring
      _ ≤ 2 ^ (16 * m) * L := Nat.mul_le_mul_right L hpow
      _ < K := hKbig
  -- Second term: 30 * b * 2^m ≤ K
  have hK16 : 2 ^ (16 * m) ≤ K := by
    calc 2 ^ (16 * m) = 2 ^ (16 * m) * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ (16 * m) * L := Nat.mul_le_mul_left _ hL
      _ ≤ K := hKbig.le
  have hb_ge : 16 * m ≤ b := Nat.le_log_of_pow_le (by decide) hK16
  obtain ⟨t, ht_eq⟩ := Nat.exists_eq_add_of_le hb_ge
  have hterm2 : 30 * b * 2 ^ m ≤ K := by
    have hm2 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    have ht2 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
    have hlin : 30 * (16 * m + t) ≤ 512 * (m + 1) * (t + 1) := by nlinarith
    have hpow : 512 * 2 ^ m * 2 ^ t * 2 ^ m ≤ 2 ^ (16 * m + t) := by
      calc 512 * 2 ^ m * 2 ^ t * 2 ^ m
          = 2 ^ 9 * 2 ^ m * 2 ^ t * 2 ^ m := by norm_num
        _ = 2 ^ (9 + m + t + m) := by rw [← pow_add, ← pow_add, ← pow_add]
        _ ≤ 2 ^ (16 * m + t) := Nat.pow_le_pow_right (by decide) (by omega)
    calc 30 * b * 2 ^ m
        = 30 * (16 * m + t) * 2 ^ m := by rw [ht_eq]
      _ ≤ (512 * (m + 1) * (t + 1)) * 2 ^ m := Nat.mul_le_mul_right _ hlin
      _ ≤ (512 * 2 ^ m * 2 ^ t) * 2 ^ m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 512 hm2) ht2)
      _ ≤ 2 ^ (16 * m + t) := hpow
      _ = 2 ^ b := by rw [ht_eq]
      _ ≤ K := hKlo
  have hdouble : 2 * K ≤ 30 * b * 2 ^ m + 124 * L * 2 ^ m := by
    calc 2 * K ≤ 2 * ((15 * b + 62 * L) * 2 ^ m) := Nat.mul_le_mul_left 2 hex
      _ = 30 * b * 2 ^ m + 124 * L * 2 ^ m := by ring
  omega

theorem main : Collatz.S.S0326 := by
  refine ⟨2 ^ 16, ?_⟩
  intro d x p hd _ hp hper
  rcases Nat.eq_zero_or_pos (oddCount (T3d d) x p) with hK0 | hKpos
  · rw [hK0]; exact Nat.zero_le _
  have hxpos : 0 < x := by
    by_contra hx0
    obtain rfl : x = 0 := by omega
    have hzero : ∀ k, (T3d d)^[k] 0 = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih]; simp [T3d]
    have hodd0 : ∀ k, oddCount (T3d d) 0 k = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp [oddCount, hzero k, ih]
    simp [hodd0] at hKpos
  have hmod (j : ℕ) : (T3d d)^[j] x = (T3d d)^[j % p] x := by
    conv_lhs => rw [← Nat.mod_add_div j p, Function.iterate_add_apply, iter_period hper]
  let values := (Finset.range p).image (fun i => (T3d d)^[i] x)
  have hxmem : x ∈ values := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩
  have hne : values.Nonempty := ⟨x, hxmem⟩
  let y := values.min' hne
  have hymem : y ∈ values := Finset.min'_mem values hne
  obtain ⟨i, _, hiy⟩ := Finset.mem_image.mp hymem
  have hmin (j : ℕ) : y ≤ (T3d d)^[j] x := by
    rw [hmod]
    exact Finset.min'_le values _
      (Finset.mem_image.mpr ⟨j % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), rfl⟩)
  have horb (j : ℕ) : (T3d d)^[j] y = (T3d d)^[j + i] x := by rw [← hiy, Function.iterate_add_apply]
  have hyper : (T3d d)^[p] y = y := by
    rw [horb, Nat.add_comm p i, Function.iterate_add_apply, hper, hiy]
  have hymin (j : ℕ) : y ≤ (T3d d)^[j] y := by rw [horb]; exact hmin _
  have hypos : 0 < y := by rw [← hiy]; exact iter_pos hd hxpos i
  have hodd : oddCount (T3d d) y p = oddCount (T3d d) x p := by
    have h₁ := oddCount_add d x i p
    have h₂ := oddCount_add d x p i
    rw [hiy] at h₁
    rw [hper, Nat.add_comm p i] at h₂
    omega
  have hsw : sw d y p = sw d x p := by rw [← hiy, sw_rotate hper]
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hlast : (T3d d)^[k] y % 2 = 0 := by
    by_contra he
    have hstep := two_T3d_odd hd (show (T3d d)^[k] y % 2 = 1 by omega)
    have hend : T3d d ((T3d d)^[k] y) = y := by simpa only [Function.iterate_succ_apply'] using hyper
    rw [hend] at hstep
    have hminLast := hymin k
    omega
  have hstart : y % 2 = 1 := by
    by_contra ho
    have hstep := two_T3d_even (d := d) (show y % 2 = 0 by omega)
    have hminNext : y ≤ T3d d y := by simpa using hymin 1
    omega
  -- 1. Hercher telescoping: 2^K ≤ (y + d)^(2^m)
  have hcut : oddCount (T3d d) y (k + 1) = oddCount (T3d d) y k := by
    rw [oddCount, hlast, Nat.add_zero]
  have hcutSw : sw d y (k + 1) = sw d y k + 1 := sw_succ d y k hlast (by rwa [hyper])
  have htele : 2 ^ oddCount (T3d d) x (k + 1) ≤ (y + d) ^ (2 ^ sw d x (k + 1)) := by
    have hb := budget hd y k
    have hb' : 2 ^ oddCount (T3d d) y k ≤ (y + d) ^ (2 ^ (sw d y k + 1)) :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < y + d)) hb
    rwa [← hcut, hodd, ← hcutSw, hsw] at hb'
  have hmpos : 0 < sw d x (k + 1) := by rw [← hsw, hcutSw]; omega
  -- 2. Strict gap 3^K < 2^p
  have hgap : 3 ^ oddCount (T3d d) x (k + 1) < 2 ^ (k + 1) := by
    have hl := (orbit_prod_lower hd (k + 1)).2 (by rwa [hodd])
    rw [hyper, hodd] at hl
    exact Nat.lt_of_mul_lt_mul_right hl
  -- 3. Product upper bound 2^p * y^K ≤ (3y + d)^K
  have hprod : 2 ^ (k + 1) * y ^ oddCount (T3d d) x (k + 1) ≤ (3 * y + d) ^ oddCount (T3d d) x (k + 1) := by
    have hu := orbit_prod_upper hd hymin (k + 1)
    rw [hyper, hodd] at hu
    have h1 : (2 ^ (k + 1) * y ^ oddCount (T3d d) x (k + 1)) * y ≤
        (3 * y + d) ^ oddCount (T3d d) x (k + 1) * y := by
      calc (2 ^ (k + 1) * y ^ oddCount (T3d d) x (k + 1)) * y
          = 2 ^ (k + 1) * y * y ^ oddCount (T3d d) x (k + 1) := by ring
        _ ≤ (3 * y + d) ^ oddCount (T3d d) x (k + 1) * y := hu
    exact Nat.le_of_mul_le_mul_right h1 hypos
  -- 4. Period upper bound p ≤ K * (log2 d + 3)
  have hper_ub : k + 1 ≤ oddCount (T3d d) x (k + 1) * (Nat.log 2 d + 3) := by
    have hu := orbit_period_upper hd hypos (k + 1)
    rw [hyper, hodd] at hu
    have h2p : 2 ^ (k + 1) ≤ (4 * d) ^ oddCount (T3d d) x (k + 1) :=
      Nat.le_of_mul_le_mul_right hu hypos
    have h4d : 4 * d ≤ 2 ^ (Nat.log 2 d + 3) := by
      have hlt : d < 2 ^ (Nat.log 2 d + 1) := Nat.lt_pow_succ_log_self (by decide) d
      calc 4 * d ≤ 4 * 2 ^ (Nat.log 2 d + 1) := Nat.mul_le_mul_left 4 hlt.le
        _ = 2 ^ (Nat.log 2 d + 3) := by
            rw [show 4 = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
    have h2p' : 2 ^ (k + 1) ≤ 2 ^ ((Nat.log 2 d + 3) * oddCount (T3d d) x (k + 1)) := by
      calc 2 ^ (k + 1) ≤ (4 * d) ^ oddCount (T3d d) x (k + 1) := h2p
        _ ≤ (2 ^ (Nat.log 2 d + 3)) ^ oddCount (T3d d) x (k + 1) := Nat.pow_le_pow_left h4d _
        _ = 2 ^ ((Nat.log 2 d + 3) * oddCount (T3d d) x (k + 1)) := (pow_mul _ _ _).symm
    have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2p'
    rwa [Nat.mul_comm] at hle
  -- 5. Rhin dip bound y ≤ d * p^15
  have hdip : y ≤ d * (k + 1) ^ 15 :=
    rhin_dip_bound (by omega) hypos hKpos hgap hprod
  exact height_bound (by omega) hmpos hKpos (by omega) hper_ub hdip htele

end Collatz.P.S0326Aux

theorem Collatz.P.S0326 : Collatz.S.S0326 := Collatz.P.S0326Aux.main
