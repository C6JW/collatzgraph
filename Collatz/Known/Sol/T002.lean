import Collatz.Known.Tasks.T002
import Collatz.Known.Sol2

namespace Collatz.Loop

/-- Parity at step `k` of `r + 2^k a` is parity of `T^k r` shifted by parity of `a`. -/
theorem parity_shift (r k a : ℕ) :
    T^[k] (r + 2 ^ k * a) % 2 = (T^[k] r % 2 + a % 2) % 2 := by
  rw [iter_add_pow, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem T002_part1 : ∀ k n m : ℕ,
    (∀ i, i < k → T^[i] n % 2 = T^[i] m % 2) ↔ n % 2 ^ k = m % 2 ^ k := by
  intro k
  induction k with
  | zero => intro n m; simp [Nat.mod_one]
  | succ k ih =>
    intro n m
    have hsplit : (∀ i, i < k + 1 → T^[i] n % 2 = T^[i] m % 2) ↔
        (∀ i, i < k → T^[i] n % 2 = T^[i] m % 2) ∧ T^[k] n % 2 = T^[k] m % 2 := by
      constructor
      · intro h; exact ⟨fun i hi => h i (by omega), h k (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_or_ge i k with h | h
        · exact h1 i h
        · rw [show i = k by omega]; exact h2
    rw [hsplit, ih, Nat.mod_pow_succ, Nat.mod_pow_succ]
    have hn := Nat.mod_add_div n (2 ^ k)
    have hm := Nat.mod_add_div m (2 ^ k)
    have hP : 0 < 2 ^ k := by positivity
    have hA := Nat.mod_lt n hP
    have hB := Nat.mod_lt m hP
    have hu := Nat.mod_lt (n / 2 ^ k) (show 0 < 2 by norm_num)
    have hv := Nat.mod_lt (m / 2 ^ k) (show 0 < 2 by norm_num)
    constructor
    · rintro ⟨h1, h2⟩
      rw [← hn, ← hm, parity_shift, parity_shift, h1] at h2
      have : n / 2 ^ k % 2 = m / 2 ^ k % 2 := by omega
      rw [h1, this]
    · intro h
      have key : n % 2 ^ k = m % 2 ^ k ∧ n / 2 ^ k % 2 = m / 2 ^ k % 2 := by
        generalize n / 2 ^ k % 2 = u at h hu
        generalize m / 2 ^ k % 2 = v at h hv
        generalize 2 ^ k = P at h hA hB hP
        interval_cases u <;> interval_cases v <;> simp at h ⊢ <;> omega
      refine ⟨key.1, ?_⟩
      rw [← hn, ← hm, parity_shift, parity_shift, key.1, key.2]

theorem T002_proved : T002_statement := by
  refine ⟨T002_part1, ?_⟩
  intro k v hv
  let f : Fin (2 ^ k) → (Fin k → Fin 2) :=
    fun n i => ⟨T^[i.1] n.1 % 2, Nat.mod_lt _ (by norm_num)⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have h : ∀ i, i < k → T^[i] a.1 % 2 = T^[i] b.1 % 2 := by
      intro i hi
      have := congrFun hab ⟨i, hi⟩
      simpa [f] using congrArg Fin.val this
    have := (T002_part1 k a.1 b.1).mp h
    rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
    exact Fin.ext this
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩
  obtain ⟨n, hn⟩ := hbij.2 (fun i => ⟨v i.1, hv i.1⟩)
  refine ⟨n.1, n.2, fun i hi => ?_⟩
  have := congrFun hn ⟨i, hi⟩
  simpa [f] using congrArg Fin.val this

end Collatz.Loop
