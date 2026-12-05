import Collatz.S.S0015

namespace Collatz.P.TagAuxNS

open Collatz Collatz.D.DeMolTag

def bcN : ℕ → List Sym
  | 0 => []
  | n + 1 => Sym.b :: Sym.c :: bcN n

theorem bcN_succ' (n : ℕ) : bcN (n + 1) = bcN n ++ [Sym.b, Sym.c] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Sym.b :: Sym.c :: bcN (n + 1) = Sym.b :: Sym.c :: bcN n ++ [Sym.b, Sym.c]
    rw [ih]; rfl

theorem phaseA : ∀ t w, step^[t] (List.replicate (2 * t) Sym.a ++ w) = w ++ bcN t := by
  intro t
  induction t with
  | zero => intro w; simp [bcN]
  | succ t ih =>
    intro w
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, List.replicate_succ, List.replicate_succ,
      Function.iterate_succ_apply]
    show step^[t] (List.replicate (2 * t) Sym.a ++ w ++ [Sym.b, Sym.c]) = _
    rw [List.append_assoc, ih]
    simp [bcN]

theorem phaseB : ∀ t w, step^[t] (bcN t ++ w) = w ++ List.replicate t Sym.a := by
  intro t
  induction t with
  | zero => intro w; simp [bcN]
  | succ t ih =>
    intro w
    rw [Function.iterate_succ_apply]
    show step^[t] (bcN t ++ w ++ [Sym.a]) = _
    rw [List.append_assoc, ih]
    simp [List.replicate_succ]

theorem phaseC : ∀ s w, step^[s] (Sym.c :: (bcN s ++ w)) = Sym.c :: (w ++ List.replicate (3 * s) Sym.a) := by
  intro s
  induction s with
  | zero => intro w; simp [bcN]
  | succ s ih =>
    intro w
    rw [Function.iterate_succ_apply]
    show step^[s] (Sym.c :: (bcN s ++ w) ++ [Sym.a, Sym.a, Sym.a]) = _
    rw [List.cons_append, List.append_assoc, ih]
    rw [show 3 * (s + 1) = 3 * s + 1 + 1 + 1 by ring]
    simp [List.replicate_succ]

theorem tag_T (n : ℕ) (hn : 2 ≤ n) :
    ∃ N, 1 ≤ N ∧ step^[N] (List.replicate n Sym.a) = List.replicate (T n) Sym.a := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t := ⟨n / 2, by omega⟩
    have hT : T (2 * t) = t := by unfold T; rw [if_pos h]; omega
    refine ⟨t + t, by omega, ?_⟩
    rw [Function.iterate_add_apply, hT]
    have h1 := phaseA t []
    rw [List.append_nil, List.nil_append] at h1
    rw [h1]
    have h2 := phaseB t []
    rw [List.append_nil, List.nil_append] at h2
    exact h2
  · obtain ⟨t', rfl⟩ : ∃ t', n = 2 * (t' + 1) + 1 := ⟨(n - 3) / 2, by omega⟩
    have hT : T (2 * (t' + 1) + 1) = 3 * t' + 5 := by unfold T; rw [if_neg (by omega)]; omega
    rw [hT]
    have h1 : step^[t' + 1] (List.replicate (2 * (t' + 1) + 1) Sym.a) = Sym.a :: Sym.b :: Sym.c :: bcN t' := by
      rw [List.replicate_succ', phaseA]; rfl
    have h2 : step (Sym.a :: Sym.b :: Sym.c :: bcN t') = Sym.c :: (bcN (t' + 1) ++ []) := by
      rw [List.append_nil, bcN_succ']; rfl
    have h3 : step^[t' + 1] (Sym.c :: (bcN (t' + 1) ++ [])) =
        Sym.c :: Sym.a :: List.replicate (3 * t' + 2) Sym.a := by
      rw [phaseC, List.nil_append, show 3 * (t' + 1) = 3 * t' + 2 + 1 by ring,
        List.replicate_succ]
    have h4 : step (Sym.c :: Sym.a :: List.replicate (3 * t' + 2) Sym.a) = List.replicate (3 * t' + 5) Sym.a := by
      show List.replicate (3 * t' + 2) Sym.a ++ [Sym.a, Sym.a, Sym.a] = _
      rw [show 3 * t' + 5 = 3 * t' + 2 + 3 by ring, List.replicate_add (3 * t' + 2) 3]; rfl
    refine ⟨1 + (t' + 1) + 1 + (t' + 1), by omega, ?_⟩
    rw [Function.iterate_add_apply step (1 + (t' + 1) + 1) (t' + 1), h1,
      Function.iterate_add_apply step (1 + (t' + 1)) 1, Function.iterate_one, h2,
      Function.iterate_add_apply step 1 (t' + 1), h3, Function.iterate_one, h4]

theorem step_short (w : List Sym) (h : w.length < 2) : step w = w := by
  match w, h with
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: _ :: r, h => simp at h

theorem iter_stable (w : List Sym) (k : ℕ) (h : (step^[k] w).length < 2) :
    ∀ j, step^[k + j] w = step^[k] w := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, step_short _ h]

theorem T_pos' {n : ℕ} (h : 0 < n) : 0 < T n := by
  unfold T; split_ifs <;> omega

end Collatz.P.TagAuxNS

open Collatz Collatz.D.DeMolTag Collatz.P.TagAuxNS in
theorem Collatz.P.S0015 : Collatz.S.S0015 := by
  intro hTag
  have key : ∀ k n, 0 < n → (step^[k] (List.replicate n Sym.a)).length < 2 → Reaches T n 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro n hn hk
      by_cases hn2 : n < 2
      · exact ⟨0, by simp; omega⟩
      obtain ⟨N, hN1, hN⟩ := tag_T n (by omega)
      have hTpos : 0 < T n := T_pos' hn
      by_cases hNk : N ≤ k
      · have hsplit : step^[k] (List.replicate n Sym.a) = step^[k - N] (List.replicate (T n) Sym.a) := by
          rw [← hN, ← Function.iterate_add_apply, Nat.sub_add_cancel hNk]
        rw [hsplit] at hk
        obtain ⟨K, hK⟩ := ih (k - N) (by omega) (T n) hTpos hk
        exact ⟨K + 1, by rw [Function.iterate_succ_apply]; exact hK⟩
      · have hs := iter_stable _ k hk (N - k)
        rw [Nat.add_sub_cancel' (by omega), hN] at hs
        have hl : (List.replicate (T n) Sym.a).length < 2 := hs ▸ hk
        rw [List.length_replicate] at hl
        exact ⟨1, by rw [Function.iterate_one]; omega⟩
  intro n hn
  obtain ⟨k, hk⟩ := hTag n hn
  exact key k n hn hk
