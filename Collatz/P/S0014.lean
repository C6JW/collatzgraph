import Collatz.S.S0014

namespace Collatz.P.S0014Aux

open Collatz Collatz.D.MixedSRS

noncomputable def stopTime (hG : Collatz.S.Goal) (v : ℕ) : ℕ :=
  if hv : 0 < v then @Nat.find (fun k => T^[k] v = 1) (Classical.decPred _) (hG v hv) else 0

theorem stopTime_T_lt (hG : Collatz.S.Goal) {m : ℕ} (hm : 2 ≤ m) :
    stopTime hG (T m) < stopTime hG m := by
  have hm0 : 0 < m := by omega
  have hTm0 : 0 < T m := by
    unfold T
    split_ifs <;> omega
  simp only [stopTime, dif_pos hm0, dif_pos hTm0]
  set k := @Nat.find (fun k => T^[k] m = 1) (Classical.decPred _) (hG m hm0) with hk_def
  have hk_spec : T^[k] m = 1 :=
    @Nat.find_spec (fun k => T^[k] m = 1) (Classical.decPred _) (hG m hm0)
  have hk_pos : 0 < k := by
    by_contra hk0
    have hkeq : k = 0 := by omega
    rw [hkeq] at hk_spec
    simp at hk_spec
    omega
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [hk'] at hk_spec
  have hhit : T^[k'] (T m) = 1 := by
    rw [← Function.iterate_succ_apply T k' m]
    exact hk_spec
  have hle : @Nat.find (fun k => T^[k] (T m) = 1) (Classical.decPred _) (hG (T m) hTm0) ≤ k' :=
    @Nat.find_min' (fun k => T^[k] (T m) = 1) (Classical.decPred _) (hG (T m) hTm0) k' hhit
  omega

def Valid : Sum ℕ ℕ → Prop
  | Sum.inl _ => True
  | Sum.inr v => 0 < v

noncomputable def stepSt (hG : Collatz.S.Goal) (st : Sum ℕ ℕ) (c : Sym) : Sum ℕ ℕ × ℕ :=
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
    | Sum.inr v => (Sum.inl 0, stopTime hG v)

theorem valid_step (hG : Collatz.S.Goal) (st : Sum ℕ ℕ) (c : Sym) (hv : Valid st) :
    Valid (stepSt hG st c).1 := by
  cases c <;> cases st <;> simp [stepSt, Valid] at hv ⊢ <;> omega

noncomputable def run (hG : Collatz.S.Goal) (st : Sum ℕ ℕ) : List Sym → Sum ℕ ℕ × ℕ
  | [] => (st, 0)
  | c :: cs =>
    let p1 := stepSt hG st c
    let p2 := run hG p1.1 cs
    (p2.1, p1.2 + p2.2)

theorem valid_run (hG : Collatz.S.Goal) (st : Sum ℕ ℕ) (u : List Sym) (hv : Valid st) :
    Valid (run hG st u).1 := by
  induction u generalizing st with
  | nil => exact hv
  | cons c cs ih => exact ih _ (valid_step hG st c hv)

theorem run_append (hG : Collatz.S.Goal) (st : Sum ℕ ℕ) (u v : List Sym) :
    run hG st (u ++ v) =
      ((run hG (run hG st u).1 v).1, (run hG st u).2 + (run hG (run hG st u).1 v).2) := by
  induction u generalizing st with
  | nil => simp [run]
  | cons c cs ih =>
    simp only [List.cons_append, run]
    rw [ih (stepSt hG st c).1]
    simp only [Nat.add_assoc]

noncomputable def measure (hG : Collatz.S.Goal) (s : List Sym) : ℕ :=
  (run hG (Sum.inl 0) s).2

theorem run_rulesA (hG : Collatz.S.Goal) (st : Sum ℕ ℕ) (lr : List Sym × List Sym)
    (hlr : lr ∈ rulesA) : run hG st lr.2 = run hG st lr.1 := by
  simp only [rulesA, List.mem_cons, List.not_mem_nil, or_false] at hlr
  rcases hlr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases st <;> simp [run, stepSt] <;> omega

theorem run_rulesB (hG : Collatz.S.Goal) (st : Sum ℕ ℕ) (lr : List Sym × List Sym)
    (hlr : lr ∈ rulesB) : run hG st lr.2 = run hG st lr.1 := by
  simp only [rulesB, List.mem_cons, List.not_mem_nil, or_false] at hlr
  rcases hlr with rfl | rfl | rfl <;> simp [run, stepSt]

theorem run_rulesD (hG : Collatz.S.Goal) (st : Sum ℕ ℕ) (hv : Valid st)
    (lr : List Sym × List Sym) (hlr : lr ∈ rulesD) :
    (run hG st lr.2).1 = (run hG st lr.1).1 ∧ (run hG st lr.2).2 < (run hG st lr.1).2 := by
  simp only [rulesD, List.mem_cons, List.not_mem_nil, or_false] at hlr
  rcases hlr with rfl | rfl
  · cases st with
    | inl b =>
      refine ⟨rfl, ?_⟩
      simp only [run, stepSt]
      omega
    | inr v =>
      simp only [Valid] at hv
      refine ⟨rfl, ?_⟩
      simp only [run, stepSt, Nat.zero_add, Nat.add_zero]
      have hT : T (2 * v) = v := by
        unfold T
        have hev : (2 * v) % 2 = 0 := by omega
        rw [if_pos hev]
        omega
      have hlt := stopTime_T_lt hG (m := 2 * v) (by omega)
      rwa [hT] at hlt
  · cases st with
    | inl b =>
      refine ⟨rfl, ?_⟩
      simp only [run, stepSt]
      omega
    | inr v =>
      simp only [Valid] at hv
      refine ⟨rfl, ?_⟩
      simp only [run, stepSt, Nat.zero_add, Nat.add_zero]
      have hT : T (2 * v + 1) = 3 * v + 2 := by
        unfold T
        have hodd : (2 * v + 1) % 2 ≠ 0 := by omega
        rw [if_neg hodd]
        omega
      have hlt := stopTime_T_lt hG (m := 2 * v + 1) (by omega)
      rwa [hT] at hlt

theorem step_measure (hG : Collatz.S.Goal) (s s' : List Sym) (h : Step rulesAll s s') :
    (measure hG s' = measure hG s ∧ Step (rulesA ++ rulesB) s s') ∨
    measure hG s' < measure hG s := by
  rcases h with ⟨x, y, lr, hlr, rfl, rfl⟩
  have h1 : measure hG (x ++ lr.1 ++ y) =
      (run hG (Sum.inl 0) x).2 + (run hG (run hG (Sum.inl 0) x).1 lr.1).2 +
        (run hG (run hG (run hG (Sum.inl 0) x).1 lr.1).1 y).2 := by
    simp only [measure, run_append]
  have h2 : measure hG (x ++ lr.2 ++ y) =
      (run hG (Sum.inl 0) x).2 + (run hG (run hG (Sum.inl 0) x).1 lr.2).2 +
        (run hG (run hG (run hG (Sum.inl 0) x).1 lr.2).1 y).2 := by
    simp only [measure, run_append]
  unfold rulesAll at hlr
  rw [List.mem_append] at hlr
  rcases hlr with hAB | hD
  · left
    refine ⟨?_, x, y, lr, hAB, rfl, rfl⟩
    rw [h1, h2]
    have heq : run hG (run hG (Sum.inl 0) x).1 lr.2 = run hG (run hG (Sum.inl 0) x).1 lr.1 := by
      rw [List.mem_append] at hAB
      rcases hAB with hA | hB
      · exact run_rulesA hG _ _ hA
      · exact run_rulesB hG _ _ hB
    rw [heq]
  · right
    rw [h1, h2]
    have hv : Valid (run hG (Sum.inl 0) x).1 := valid_run hG (Sum.inl 0) x trivial
    have ht := run_rulesD hG _ hv lr hD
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

end Collatz.P.S0014Aux

theorem Collatz.P.S0014 : Collatz.S.S0014 := by
  intro hG h11
  rintro ⟨seq, hseq⟩
  have hnoninc : ∀ i, Collatz.P.S0014Aux.measure hG (seq (i + 1)) ≤
      Collatz.P.S0014Aux.measure hG (seq i) := by
    intro i
    rcases Collatz.P.S0014Aux.step_measure hG _ _ (hseq i) with ⟨heq, _⟩ | hlt <;> omega
  obtain ⟨i0, hi0⟩ :=
    Collatz.P.S0014Aux.nat_noninc_const (fun i => Collatz.P.S0014Aux.measure hG (seq i)) hnoninc
  apply h11.1
  refine ⟨fun j => seq (i0 + j), fun j => ?_⟩
  have hstep := Collatz.P.S0014Aux.step_measure hG _ _ (hseq (i0 + j))
  have heq1 := hi0 j
  have heq2 := hi0 (j + 1)
  rw [← Nat.add_assoc] at heq2
  rcases hstep with ⟨_, hAB⟩ | hlt
  · dsimp only; rw [← Nat.add_assoc]; exact hAB
  · omega
