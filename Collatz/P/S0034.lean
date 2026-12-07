import Collatz.S.S0034

namespace Collatz.P.S0034Aux

open Collatz.D.MixedSRS

def v2 (n : ℕ) : ℕ :=
  if n > 0 ∧ n % 2 = 0 then 1 + v2 (n / 2) else 0
termination_by n
decreasing_by omega

theorem v2_two_mul {n : ℕ} (hn : 0 < n) : v2 (2 * n) = 1 + v2 n := by
  conv_lhs => unfold v2
  have hcond : 2 * n > 0 ∧ (2 * n) % 2 = 0 := by omega
  rw [if_pos hcond]
  have hdiv : 2 * n / 2 = n := by omega
  rw [hdiv]

theorem v2_three_mul (n : ℕ) : v2 (3 * n) = v2 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; rfl
    · by_cases hev : n % 2 = 0
      · conv_lhs => unfold v2
        conv_rhs => unfold v2
        have h1 : 3 * n > 0 ∧ (3 * n) % 2 = 0 := by omega
        have h2 : n > 0 ∧ n % 2 = 0 := by omega
        rw [if_pos h1, if_pos h2]
        have hdiv : 3 * n / 2 = 3 * (n / 2) := by omega
        rw [hdiv, ih (n / 2) (by omega)]
      · conv_lhs => unfold v2
        conv_rhs => unfold v2
        have h1 : ¬ (3 * n > 0 ∧ (3 * n) % 2 = 0) := by omega
        have h2 : ¬ (n > 0 ∧ n % 2 = 0) := by omega
        rw [if_neg h1, if_neg h2]

def stepSt (st : Sum ℕ ℕ) (c : Sym) : Sum ℕ ℕ × ℕ :=
  match c with
  | Sym.L => (Sum.inr 1, 0)
  | Sym.f => match st with
    | Sum.inl b => (Sum.inl (b + 1), 0)
    | Sum.inr v => (Sum.inr (2 * v), 0)
  | Sym.t => match st with
    | Sum.inl b => (Sum.inl (b + 1), 0)
    | Sum.inr v => (Sum.inr (2 * v + 1), 0)
  | Sym.d0 => match st with
    | Sum.inl b => (Sum.inl b, 0)
    | Sum.inr v => (Sum.inr (3 * v), 0)
  | Sym.d1 => match st with
    | Sum.inl b => (Sum.inl b, 0)
    | Sum.inr v => (Sum.inr (3 * v + 1), 0)
  | Sym.d2 => match st with
    | Sum.inl b => (Sum.inl b, 0)
    | Sum.inr v => (Sum.inr (3 * v + 2), 0)
  | Sym.R => match st with
    | Sum.inl b => (Sum.inl 0, b)
    | Sum.inr v => (Sum.inl 0, v2 (v + 1))

def run (st : Sum ℕ ℕ) : List Sym → Sum ℕ ℕ × ℕ
  | [] => (st, 0)
  | c :: cs =>
    let p1 := stepSt st c
    let p2 := run p1.1 cs
    (p2.1, p1.2 + p2.2)

theorem run_append (st : Sum ℕ ℕ) (u v : List Sym) :
    run st (u ++ v) =
      ((run (run st u).1 v).1, (run st u).2 + (run (run st u).1 v).2) := by
  induction u generalizing st with
  | nil => simp [run]
  | cons c cs ih =>
    simp only [List.cons_append, run]
    rw [ih (stepSt st c).1]
    simp only [Nat.add_assoc]

def measure (s : List Sym) : ℕ := (run (Sum.inl 0) s).2

theorem run_rulesA (st : Sum ℕ ℕ) (lr : List Sym × List Sym) (hlr : lr ∈ rulesA) :
    run st lr.2 = run st lr.1 := by
  simp only [rulesA, List.mem_cons, List.not_mem_nil, or_false] at hlr
  rcases hlr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases st <;> simp [run, stepSt] <;> omega

theorem run_rulesB (st : Sum ℕ ℕ) (lr : List Sym × List Sym) (hlr : lr ∈ rulesB) :
    run st lr.2 = run st lr.1 := by
  simp only [rulesB, List.mem_cons, List.not_mem_nil, or_false] at hlr
  rcases hlr with rfl | rfl | rfl <;> simp [run, stepSt]

theorem run_tR (st : Sum ℕ ℕ) :
    (run st [Sym.d2, Sym.R]).1 = (run st [Sym.t, Sym.R]).1 ∧
    (run st [Sym.d2, Sym.R]).2 < (run st [Sym.t, Sym.R]).2 := by
  cases st with
  | inl b =>
    refine ⟨rfl, ?_⟩
    simp only [run, stepSt]
    omega
  | inr v =>
    refine ⟨rfl, ?_⟩
    simp only [run, stepSt]
    have h1 : 3 * v + 2 + 1 = 3 * (v + 1) := by omega
    have h2 : 2 * v + 1 + 1 = 2 * (v + 1) := by omega
    rw [h1, h2, v2_three_mul, v2_two_mul (by omega : 0 < v + 1)]
    omega

theorem step_measure (s s' : List Sym)
    (h : Step (rulesA ++ rulesB ++ [([Sym.t, Sym.R], [Sym.d2, Sym.R])]) s s') :
    (measure s' = measure s ∧ Step (rulesA ++ rulesB) s s') ∨ measure s' < measure s := by
  rcases h with ⟨x, y, lr, hlr, rfl, rfl⟩
  have h1 : measure (x ++ lr.1 ++ y) =
      (run (Sum.inl 0) x).2 + (run (run (Sum.inl 0) x).1 lr.1).2 +
        (run (run (run (Sum.inl 0) x).1 lr.1).1 y).2 := by
    simp only [measure, run_append]
  have h2 : measure (x ++ lr.2 ++ y) =
      (run (Sum.inl 0) x).2 + (run (run (Sum.inl 0) x).1 lr.2).2 +
        (run (run (run (Sum.inl 0) x).1 lr.2).1 y).2 := by
    simp only [measure, run_append]
  rw [List.mem_append] at hlr
  rcases hlr with hAB | hD
  · left
    refine ⟨?_, x, y, lr, hAB, rfl, rfl⟩
    rw [h1, h2]
    have heq : run (run (Sum.inl 0) x).1 lr.2 = run (run (Sum.inl 0) x).1 lr.1 := by
      rw [List.mem_append] at hAB
      rcases hAB with hA | hB
      · exact run_rulesA _ _ hA
      · exact run_rulesB _ _ hB
    rw [heq]
  · right
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    subst hD
    rw [h1, h2]
    dsimp only
    have ht := run_tR (run (Sum.inl 0) x).1
    rw [ht.1]
    omega

theorem nat_noninc_const (f : ℕ → ℕ) (h : ∀ i, f (i + 1) ≤ f i) :
    ∃ i0, ∀ j, f (i0 + j) = f i0 := by
  suffices ∀ m (g : ℕ → ℕ), (∀ i, g (i + 1) ≤ g i) → g 0 ≤ m →
      ∃ i0, ∀ j, g (i0 + j) = g i0 by
    exact this (f 0) f h (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
    intro g hg h0
    refine ⟨0, fun j => ?_⟩
    simp only [Nat.zero_add]
    induction j with
    | zero => rfl
    | succ j ih =>
      have := hg j
      omega
  | succ m ih =>
    intro g hg h0
    by_cases hdrop : ∃ k, g k < g 0
    · rcases hdrop with ⟨k, hk⟩
      have hshift : ∀ i, g (k + (i + 1)) ≤ g (k + i) := fun i => by
        rw [← Nat.add_assoc]; exact hg (k + i)
      have hle0 : g (k + 0) ≤ m := by simp only [Nat.add_zero]; omega
      obtain ⟨i0, hi0⟩ := ih (fun i => g (k + i)) hshift hle0
      refine ⟨k + i0, fun j => ?_⟩
      rw [Nat.add_assoc]; exact hi0 j
    · refine ⟨0, fun j => ?_⟩
      simp only [Nat.zero_add]
      have hle : g j ≤ g 0 := by
        induction j with
        | zero => exact Nat.le_refl _
        | succ j ihj => exact Nat.le_trans (hg j) ihj
      have hge : ¬ g j < g 0 := fun hlt => hdrop ⟨j, hlt⟩
      omega

end Collatz.P.S0034Aux

theorem Collatz.P.S0034 : Collatz.S.S0034 := by
  intro h11
  rintro ⟨seq, hseq⟩
  have hnoninc : ∀ i, Collatz.P.S0034Aux.measure (seq (i + 1)) ≤
      Collatz.P.S0034Aux.measure (seq i) := by
    intro i
    rcases Collatz.P.S0034Aux.step_measure _ _ (hseq i) with ⟨heq, _⟩ | hlt <;> omega
  obtain ⟨i0, hi0⟩ :=
    Collatz.P.S0034Aux.nat_noninc_const (fun i => Collatz.P.S0034Aux.measure (seq i)) hnoninc
  apply h11.1
  refine ⟨fun j => seq (i0 + j), fun j => ?_⟩
  have hstep := Collatz.P.S0034Aux.step_measure _ _ (hseq (i0 + j))
  have heq1 := hi0 j
  have heq2 := hi0 (j + 1)
  rw [← Nat.add_assoc] at heq2
  rcases hstep with ⟨_, hAB⟩ | hlt
  · dsimp only; rw [← Nat.add_assoc]; exact hAB
  · omega
