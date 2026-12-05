import Collatz.S.S0011
import Mathlib.Tactic

namespace Collatz.P.S0011Aux

open Collatz.D.MixedSRS

def isB : Sym → ℕ
  | Sym.f => 1
  | Sym.t => 1
  | _ => 0

def isT : Sym → ℕ
  | Sym.d0 => 1
  | Sym.d1 => 1
  | Sym.d2 => 1
  | _ => 0

def bc : List Sym → ℕ
  | [] => 0
  | s :: l => isB s + bc l

def tc : List Sym → ℕ
  | [] => 0
  | s :: l => isT s + tc l

def sl : List Sym → ℕ
  | [] => 0
  | s :: l => isB s * tc l + sl l

theorem bc_app (u v : List Sym) : bc (u ++ v) = bc u + bc v := by
  induction u with
  | nil => simp [bc]
  | cons s u ih => simp [bc, ih]; ring

theorem tc_app (u v : List Sym) : tc (u ++ v) = tc u + tc v := by
  induction u with
  | nil => simp [tc]
  | cons s u ih => simp [tc, ih]; ring

theorem sl_app (u v : List Sym) : sl (u ++ v) = sl u + sl v + bc u * tc v := by
  induction u with
  | nil => simp [sl, bc]
  | cons s u ih => simp [sl, bc, ih, tc_app]; ring

theorem term_of_measure (rules : List (List Sym × List Sym)) (m1 m2 : List Sym → ℕ)
    (h : ∀ s s', Step rules s s' → m1 s' < m1 s ∨ (m1 s' = m1 s ∧ m2 s' < m2 s)) :
    Terminating rules := by
  rintro ⟨seq, hseq⟩
  have wf : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) :=
    WellFounded.prod_lex wellFounded_lt wellFounded_lt
  obtain ⟨p, ⟨i, rfl⟩, hmin⟩ := wf.has_min (Set.range fun i => (m1 (seq i), m2 (seq i)))
    ⟨_, 0, rfl⟩
  apply hmin _ ⟨i + 1, rfl⟩
  rw [Prod.lex_def]
  exact h _ _ (hseq i)

theorem expand (x l y : List Sym) :
    bc (x ++ l ++ y) = bc x + bc l + bc y ∧ tc (x ++ l ++ y) = tc x + tc l + tc y ∧
    sl (x ++ l ++ y) = sl x + sl l + sl y + bc x * tc l + bc x * tc y + bc l * tc y := by
  refine ⟨by rw [bc_app, bc_app], by rw [tc_app, tc_app], ?_⟩
  simp only [sl_app, bc_app, tc_app]; ring

end Collatz.P.S0011Aux

open Collatz.D.MixedSRS Collatz.P.S0011Aux in
theorem Collatz.P.S0011 : Collatz.S.S0011 := by
  constructor
  · apply term_of_measure _ tc sl
    rintro s s' ⟨x, y, lr, hlr, rfl, rfl⟩
    obtain ⟨_, t1, s1⟩ := expand x lr.1 y
    obtain ⟨_, t2, s2⟩ := expand x lr.2 y
    rw [t1, t2, s1, s2]
    simp only [rulesA, rulesB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hlr
    rcases hlr with (h | h | h | h | h | h) | (h | h | h) <;> subst h <;>
      simp [bc, tc, sl, isB, isT]
  · apply term_of_measure _ bc sl
    rintro s s' ⟨x, y, lr, hlr, rfl, rfl⟩
    obtain ⟨b1, _, s1⟩ := expand x lr.1 y
    obtain ⟨b2, _, s2⟩ := expand x lr.2 y
    rw [b1, b2, s1, s2]
    simp only [rulesA, rulesD, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hlr
    rcases hlr with (h | h | h | h | h | h) | (h | h) <;> subst h <;>
      simp [bc, tc, sl, isB, isT]
