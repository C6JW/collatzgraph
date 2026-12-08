import Collatz.S.S0101
import Collatz.P.S0032
import Mathlib.Tactic

namespace Collatz.P.S0101Aux

open Collatz.D.MixedSRS
open Collatz.P.S0032Aux (v2 v2_three_mul v2_two_mul)

/-- Replace every factor of 2 in `n` by a factor of 3. -/
def eval3 (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else if n % 2 = 0 then 3 * eval3 (n / 2)
  else n
termination_by n
decreasing_by omega

theorem eval3_odd {n : ℕ} (h : n % 2 = 1) : eval3 n = n := by
  unfold eval3
  have h0 : n ≠ 0 := by omega
  have h2 : n % 2 ≠ 0 := by omega
  simp [h0, h2]

theorem eval3_two_mul (n : ℕ) : eval3 (2 * n) = 3 * eval3 n := by
  by_cases hn : n = 0
  · subst hn; simp [eval3]
  · conv_lhs => unfold eval3
    have h0 : 2 * n ≠ 0 := by omega
    have h2 : (2 * n) % 2 = 0 := by omega
    have hd : (2 * n) / 2 = n := by omega
    simp [h0, h2, hd]

theorem eval3_three_mul (n : ℕ) : eval3 (3 * n) = 3 * eval3 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; simp [eval3]
    · rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · have h2 : n = 2 * (n / 2) := by omega
        have hlt : n / 2 < n := by omega
        calc
          eval3 (3 * n) = eval3 (2 * (3 * (n / 2))) := by congr 1; omega
          _ = 3 * eval3 (3 * (n / 2)) := eval3_two_mul _
          _ = 3 * (3 * eval3 (n / 2)) := by rw [ih (n / 2) hlt]
          _ = 3 * eval3 (2 * (n / 2)) := by rw [eval3_two_mul]
          _ = 3 * eval3 n := by rw [← h2]
      · have ho3 : (3 * n) % 2 = 1 := by omega
        rw [eval3_odd ho3, eval3_odd ho]

theorem v2_odd {n : ℕ} (h : n % 2 = 1) : v2 n = 0 := by
  unfold v2
  have h2 : n % 2 ≠ 0 := by omega
  simp [h2]

-- Right state stores the represented value minus one (so value x = w + 1, and x + 1 = w + 2).
def stepSt (st : Sum ℕ ℕ) (c : Sym) : Sum ℕ ℕ × ℕ :=
  match c, st with
  | .L, _ => (.inr 0, 0)
  | .f, .inr w => (.inr (2*w+1), 0)
  | .t, .inr w => (.inr (2*w+2), 0)
  | .d0, .inr w => (.inr (3*w+2), 0)
  | .d1, .inr w => (.inr (3*w+3), 0)
  | .d2, .inr w => (.inr (3*w+4), 0)
  | .R, .inr w => (.inl 0, eval3 (w + 2) + v2 (w + 2))
  | .f, .inl b | .t, .inl b => (.inl (b+1), 0)
  | .d0, .inl b | .d1, .inl b | .d2, .inl b => (.inl b, 0)
  | .R, .inl b => (.inl 0, b)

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
  | inr w =>
    refine ⟨rfl, ?_⟩
    simp only [run, stepSt]
    have h1 : 3 * w + 4 + 2 = 3 * (w + 2) := by omega
    have h2 : 2 * w + 2 + 2 = 2 * (w + 2) := by omega
    rw [h1, h2, eval3_three_mul, eval3_two_mul, v2_three_mul, v2_two_mul (by omega : 0 < w + 2)]
    omega

theorem run_ftfR (st : Sum ℕ ℕ) :
    (run st [Sym.f, Sym.t, Sym.R]).1 = (run st [Sym.f, Sym.t, Sym.f, Sym.R]).1 ∧
    (run st [Sym.f, Sym.t, Sym.R]).2 < (run st [Sym.f, Sym.t, Sym.f, Sym.R]).2 := by
  cases st with
  | inl b =>
    refine ⟨rfl, ?_⟩
    simp only [run, stepSt]
    omega
  | inr w =>
    refine ⟨rfl, ?_⟩
    simp only [run, stepSt]
    have hL : 2 * (2 * (2 * w + 1) + 2) + 1 + 2 = 8 * w + 11 := by omega
    have hR : 2 * (2 * w + 1) + 2 + 2 = 2 * (2 * w + 3) := by omega
    rw [hL, hR]
    have ho1 : (8 * w + 11) % 2 = 1 := by omega
    have ho2 : (2 * w + 3) % 2 = 1 := by omega
    rw [eval3_odd ho1, v2_odd ho1, eval3_two_mul, eval3_odd ho2,
        v2_two_mul (by omega : 0 < 2 * w + 3), v2_odd ho2]
    omega

private abbrev realRules :=
  rulesA ++ rulesB ++
    [([Sym.f, Sym.t, Sym.f, Sym.R], [Sym.f, Sym.t, Sym.R]), ([Sym.t, Sym.R], [Sym.d2, Sym.R])]

theorem step_measure (s s' : List Sym) (h : Step realRules s s') :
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
    rcases hD with rfl | rfl
    · rw [h1, h2]
      dsimp only
      have ht := run_ftfR (run (Sum.inl 0) x).1
      rw [ht.1]
      omega
    · rw [h1, h2]
      dsimp only
      have ht := run_tR (run (Sum.inl 0) x).1
      rw [ht.1]
      omega

theorem real_terminates : Terminating realRules := by
  rintro ⟨seq, hseq⟩
  have hnoninc : ∀ i, measure (seq (i + 1)) ≤ measure (seq i) := by
    intro i
    rcases step_measure _ _ (hseq i) with ⟨heq, _⟩ | hlt <;> omega
  obtain ⟨i0, hi0⟩ :=
    Collatz.P.S0032Aux.nat_noninc_const (fun i => measure (seq i)) hnoninc
  apply Collatz.P.S0032Aux.term_AB
  refine ⟨fun j => seq (i0 + j), fun j => ?_⟩
  have hstep := step_measure _ _ (hseq (i0 + j))
  have heq1 := hi0 j
  have heq2 := hi0 (j + 1)
  rw [← Nat.add_assoc] at heq2
  rcases hstep with ⟨_, hAB⟩ | hlt
  · dsimp only; rw [← Nat.add_assoc]; exact hAB
  · omega

open Sym

private abbrev twinRules :=
  rulesA ++ rulesB ++
    [([f, t, f, R], [f, t, R]), ([t, R], [d1, R])]

-- Successive rewrites spell out the cycle 5 → 7 → 10 → 5, where 10 ≡ 2 (mod 8).
private def word : Fin 7 → List Sym :=
  ![[L,f,t,R], [L,f,d1,R], [L,d0,t,R], [L,t,t,R], [L,t,d1,R], [L,d2,f,R], [L,f,t,f,R]]

private theorem cycle_step (i : Fin 7) : Step twinRules (word i) (word (i + 1)) := by
  fin_cases i
  · exact ⟨[L,f], [], ([t,R], [d1,R]), by decide, rfl, rfl⟩
  · exact ⟨[L], [R], ([f,d1], [d0,t]), by decide, rfl, rfl⟩
  · exact ⟨[], [t,R], ([L,d0], [L,t]), by decide, rfl, rfl⟩
  · exact ⟨[L,t], [], ([t,R], [d1,R]), by decide, rfl, rfl⟩
  · exact ⟨[L], [R], ([t,d1], [d2,f]), by decide, rfl, rfl⟩
  · exact ⟨[], [f,R], ([L,d2], [L,f,t]), by decide, rfl, rfl⟩
  · exact ⟨[L], [], ([f,t,f,R], [f,t,R]), by decide, rfl, rfl⟩

theorem twin_loops : ¬ Terminating twinRules := by
  intro terminates
  let phase : ℕ → Fin 7 := Nat.rec 0 (fun _ j => j + 1)
  exact terminates ⟨fun i => word (phase i), fun i => cycle_step (phase i)⟩

end Collatz.P.S0101Aux

theorem Collatz.P.S0101 : Collatz.S.S0101 :=
  ⟨Collatz.P.S0101Aux.twin_loops, Collatz.P.S0101Aux.real_terminates⟩
