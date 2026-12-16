import Collatz.S.S0506
import Collatz.P.S0125
import Collatz.P.S0365

namespace Collatz.P.S0506Aux

open Polynomial Collatz.D.CarryLessFamily Collatz.D.CarryLessGeneral
open Collatz.P.S0125Aux Collatz.P.S0365Aux

lemma poly_five : poly 5 = X ^ 2 + 1 := by
  have h5 : (5 : ℕ) = 2 ^ 2 + 1 := by norm_num
  rw [h5, poly_two_pow_add 2 1 (by norm_num), poly_one]

lemma CL5_eq_CLG5 (n : ℕ) : CL5 n = CLG 5 n := by
  unfold CL5 CLG
  split_ifs with h
  · rfl
  · congr 1
    apply poly_inj
    have h4 : poly (4 * n) = X ^ 2 * poly n := by
      have : 4 * n = 2 * (2 * n) := by omega
      rw [this, poly_double, poly_double]; ring
    rw [poly_xor, poly_xor, h4, poly_one, poly_xor, poly_mul, poly_five, poly_one]
    ring

lemma CL5_iter_eq (t n : ℕ) : CL5^[t] n = (CLG 5)^[t] n := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, CL5_eq_CLG5, ih]

/-- Inverse of `poly` for polynomials of degree `< d`. -/
noncomputable def unpolyAux : ℕ → R → ℕ
  | 0, _ => 0
  | d + 1, p => (p.coeff 0).val + 2 * unpolyAux d p.divX

lemma unpolyAux_lt (d : ℕ) (p : R) : unpolyAux d p < 2 ^ d := by
  induction d generalizing p with
  | zero => simp [unpolyAux]
  | succ d ih =>
    simp only [unpolyAux, pow_succ']
    have hval : (p.coeff 0).val < 2 := ZMod.val_lt _
    have := ih p.divX
    omega

lemma poly_unpolyAux (d : ℕ) (p : R) (hp : p = 0 ∨ p.natDegree < d) :
    poly (unpolyAux d p) = p := by
  induction d generalizing p with
  | zero =>
    rcases hp with rfl | h
    · simp [unpolyAux]
    · omega
  | succ d ih =>
    simp only [unpolyAux]
    set b := (p.coeff 0).val with hb_def
    have hb2 : b < 2 := ZMod.val_lt _
    have hdiv : (b + 2 * unpolyAux d p.divX) / 2 = unpolyAux d p.divX := by omega
    have hmod : (b + 2 * unpolyAux d p.divX) % 2 = b := by omega
    have hcast : ((b + 2 * unpolyAux d p.divX : ℕ) : ZMod 2) = p.coeff 0 := by
      rw [← cast_bit, hmod, hb_def, ZMod.natCast_zmod_val]
    have hdivX_hp : p.divX = 0 ∨ p.divX.natDegree < d := by
      by_cases h0 : p.divX = 0
      · exact Or.inl h0
      · right
        rcases hp with rfl | hlt
        · simp at h0
        · have hle : p.divX.natDegree ≤ p.natDegree - 1 := by
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro i hi
            rw [Polynomial.coeff_divX]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hpos : 1 ≤ p.natDegree := by
            by_contra h1
            have hd0 : p.natDegree = 0 := by omega
            apply h0
            ext i
            rw [Polynomial.coeff_divX, Polynomial.coeff_zero]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          omega
    rw [S0125Aux.expand, hdiv, hcast, ih p.divX hdivX_hp]
    ext i
    cases i with
    | zero => simp
    | succ i => simp [Polynomial.coeff_divX]

/-- Cyclic left shift of a subset `S ⊆ {0, ..., P-1}` by 1. -/
def rotIdx (P i : ℕ) : ℕ := if i = 0 then P - 1 else i - 1

def rot (P : ℕ) (S : Finset ℕ) : Finset ℕ := S.image (rotIdx P)

lemma rotIdx_injOn (P : ℕ) : Set.InjOn (rotIdx P) (Finset.range P : Set ℕ) := by
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  unfold rotIdx at hab
  split_ifs at hab <;> omega

lemma rot_subset_range {P : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range P) :
    rot P S ⊆ Finset.range P := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  have hxP := Finset.mem_range.mp (hS hx)
  rw [Finset.mem_range]
  unfold rotIdx
  split_ifs <;> omega

lemma rot_card {P : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range P) :
    (rot P S).card = S.card :=
  Finset.card_image_of_injOn ((rotIdx_injOn P).mono (by exact_mod_cast hS))

lemma mem_rot_iff {P : ℕ} (hP : 0 < P) {S : Finset ℕ} (hS : S ⊆ Finset.range P)
    {x : ℕ} (hx : x < P) :
    x ∈ rot P S ↔ (x + 1) % P ∈ S := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨y, hy, hyx⟩
    have hyP := Finset.mem_range.mp (hS hy)
    unfold rotIdx at hyx
    have hy_eq : y = (x + 1) % P := by
      split_ifs at hyx with h0
      · subst h0
        have : x + 1 = P := by omega
        rw [this, Nat.mod_self]
      · have : x + 1 = y := by omega
        rw [this, Nat.mod_eq_of_lt hyP]
    rwa [← hy_eq]
  · intro h
    refine Finset.mem_image.mpr ⟨(x + 1) % P, h, ?_⟩
    unfold rotIdx
    by_cases hxP : x + 1 = P
    · rw [hxP, Nat.mod_self]; simp; omega
    · have hlt : x + 1 < P := by omega
      rw [Nat.mod_eq_of_lt hlt]
      simp

lemma rot_iter_subset {P : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range P) :
    ∀ t : ℕ, (rot P)^[t] S ⊆ Finset.range P
  | 0 => hS
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact rot_subset_range (rot_iter_subset hS t)

lemma rot_iter_card {P : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range P) :
    ∀ t : ℕ, ((rot P)^[t] S).card = S.card
  | 0 => rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply', rot_card (rot_iter_subset hS t), rot_iter_card hS t]

lemma mem_rot_iter_iff {P : ℕ} (hP : 0 < P) {S : Finset ℕ} (hS : S ⊆ Finset.range P) :
    ∀ t x : ℕ, x < P → (x ∈ (rot P)^[t] S ↔ (x + t) % P ∈ S)
  | 0, x, hx => by simp [Nat.mod_eq_of_lt hx]
  | t + 1, x, hx => by
    rw [Function.iterate_succ_apply', mem_rot_iff hP (rot_iter_subset hS t) hx,
      mem_rot_iter_iff hP hS t ((x + 1) % P) (Nat.mod_lt _ hP)]
    have hmod : ((x + 1) % P + t) % P = (x + (t + 1)) % P := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [hmod]

lemma rot_iter_self {P : ℕ} (hP : 0 < P) {S : Finset ℕ} (hS : S ⊆ Finset.range P) :
    (rot P)^[P] S = S := by
  ext x
  by_cases hx : x < P
  · rw [mem_rot_iter_iff hP hS P x hx, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · constructor
    · intro h; exact absurd (Finset.mem_range.mp (rot_iter_subset hS P h)) hx
    · intro h; exact absurd (Finset.mem_range.mp (hS h)) hx

/-- Number of elements of `S` strictly less than `i`. -/
def cntBefore (S : Finset ℕ) (i : ℕ) : ℕ := (S.filter (· < i)).card

lemma cntBefore_lt_card {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) : cntBefore S i < S.card := by
  unfold cntBefore
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨i, hi, by simp⟩

/-- The polynomial `R(S) = ∑_{i ∈ S} (X^2 + 1)^(m - 1 - cntBefore S i) * X^i`. -/
noncomputable def wordPoly (m : ℕ) (S : Finset ℕ) : R :=
  ∑ i ∈ S, (X ^ 2 + 1 : R) ^ (m - 1 - cntBefore S i) * X ^ i

lemma M_pow_two_pow (k : ℕ) (hk : 1 ≤ k) :
    (X ^ 2 + 1 : R) ^ (2 ^ (k - 1)) = X ^ (2 ^ k) + 1 := by
  rw [add_pow_two_pow (X ^ 2) 1 (k - 1), one_pow, ← pow_mul]
  have hexp : 2 * 2 ^ (k - 1) = 2 ^ k := by
    cases k with
    | zero => omega
    | succ k' => simp [pow_succ']
  rw [hexp]

lemma wordPoly_eval_one {m : ℕ} (hm : 1 ≤ m) {S : Finset ℕ} (hcard : S.card = m) :
    (wordPoly m S).eval 1 = 1 := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  set mx := S.max' hne with hmx_def
  have hmx_mem : mx ∈ S := Finset.max'_mem S hne
  have hcnt_mx : cntBefore S mx = m - 1 := by
    have hfilt : S.filter (· < mx) = S.erase mx := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · intro ⟨hy, hlt⟩; exact ⟨ne_of_lt hlt, hy⟩
      · intro ⟨hne', hy⟩
        exact ⟨hy, lt_of_le_of_ne (Finset.le_max' S y hy) hne'⟩
    unfold cntBefore
    rw [hfilt, Finset.card_erase_of_mem hmx_mem, hcard]
  unfold wordPoly
  change (Polynomial.evalRingHom (1 : ZMod 2)) (∑ i ∈ S, (X ^ 2 + 1 : R) ^ (m - 1 - cntBefore S i) * X ^ i) = 1
  rw [map_sum]
  simp only [Polynomial.coe_evalRingHom]
  rw [Finset.sum_eq_single mx]
  · simp [hcnt_mx]
  · intro i hi hne'
    have hlt : i < mx := lt_of_le_of_ne (Finset.le_max' S i hi) hne'
    have hcnt_lt : cntBefore S i + 1 < m := by
      have hsub : insert i (S.filter (· < i)) ⊆ S.erase mx := by
        intro y hy
        rw [Finset.mem_erase]
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact ⟨ne_of_lt hlt, hi⟩
        · have hy'' := Finset.mem_filter.mp hy'
          exact ⟨ne_of_lt (lt_trans hy''.2 hlt), hy''.1⟩
      have hnotmem : i ∉ S.filter (· < i) := by simp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_erase_of_mem hmx_mem, hcard] at hle
      unfold cntBefore; omega
    have hpos : 0 < m - 1 - cntBefore S i := by omega
    have hM1 : ((X ^ 2 + 1 : R).eval 1) = 0 := by
      simp [CharTwo.add_self_eq_zero]
    rw [Polynomial.eval_mul, Polynomial.eval_pow, hM1, zero_pow (by omega), zero_mul]
  · intro h; exact absurd hmx_mem h

lemma wordPoly_ne_zero {m : ℕ} (hm : 1 ≤ m) {S : Finset ℕ} (hcard : S.card = m) :
    wordPoly m S ≠ 0 := by
  intro h0
  have := wordPoly_eval_one hm hcard
  rw [h0, Polynomial.eval_zero] at this
  exact zero_ne_one this

lemma wordPoly_natDegree_lt {P m : ℕ} (h2m : 2 * m = P) (hP : 0 < P)
    {S : Finset ℕ} (hS : S ⊆ Finset.range P) :
    (wordPoly m S).natDegree < 2 * P := by
  unfold wordPoly
  have hle : (∑ i ∈ S, (X ^ 2 + 1 : R) ^ (m - 1 - cntBefore S i) * X ^ i).natDegree ≤ 2 * P - 1 := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    have hiP := Finset.mem_range.mp (hS hi)
    have hM_deg : (X ^ 2 + 1 : R).natDegree = 2 := by
      have hlt : (1 : R).natDegree < (X ^ 2 : R).natDegree := by simp
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    calc
      ((X ^ 2 + 1 : R) ^ (m - 1 - cntBefore S i) * X ^ i).natDegree
          ≤ ((X ^ 2 + 1 : R) ^ (m - 1 - cntBefore S i)).natDegree + (X ^ i : R).natDegree :=
            Polynomial.natDegree_mul_le
      _ ≤ (m - 1 - cntBefore S i) * (X ^ 2 + 1 : R).natDegree + i := by
            rw [Polynomial.natDegree_X_pow]
            exact Nat.add_le_add_right Polynomial.natDegree_pow_le _
      _ ≤ 2 * P - 1 := by rw [hM_deg]; omega
  omega

/-- Key cyclic-shift identity when `0 ∉ S`: `X * wordPoly m (rot P S) = wordPoly m S`. -/
lemma X_mul_wordPoly_rot_even {P m : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range P)
    (h0 : 0 ∉ S) :
    X * wordPoly m (rot P S) = wordPoly m S := by
  unfold wordPoly
  rw [Finset.mul_sum]
  change ∑ i ∈ S.image (rotIdx P),
      X * ((X ^ 2 + 1 : R) ^ (m - 1 - cntBefore (rot P S) i) * X ^ i) = _
  rw [Finset.sum_image ((rotIdx_injOn P).mono (by exact_mod_cast hS))]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi0 : i ≠ 0 := fun h => h0 (h ▸ hi)
  have hrot : rotIdx P i = i - 1 := by unfold rotIdx; simp [hi0]
  have hcnt : cntBefore (rot P S) (i - 1) = cntBefore S i := by
    unfold cntBefore rot
    have himg : (S.image (rotIdx P)).filter (· < i - 1) = (S.filter (· < i)).image (rotIdx P) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hlt⟩
        have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        unfold rotIdx at hlt; simp [hx0] at hlt; omega
      · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
        have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        unfold rotIdx; simp [hx0]; omega
    rw [himg, Finset.card_image_of_injOn]
    exact (rotIdx_injOn P).mono (by exact_mod_cast (Finset.filter_subset _ S).trans hS)
  rw [hrot, hcnt]
  have hX : X * X ^ (i - 1) = (X : R) ^ i := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  calc
    X * ((X ^ 2 + 1 : R) ^ (m - 1 - cntBefore S i) * X ^ (i - 1))
        = (X ^ 2 + 1 : R) ^ (m - 1 - cntBefore S i) * (X * X ^ (i - 1)) := by ring
    _ = (X ^ 2 + 1 : R) ^ (m - 1 - cntBefore S i) * X ^ i := by rw [hX]

/-- Key cyclic-shift identity when `0 ∈ S`: `X * wordPoly m (rot P S) = (X^2+1) * wordPoly m S + 1`. -/
lemma X_mul_wordPoly_rot_odd {k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ}
    (hS : S ⊆ Finset.range (2 ^ k)) (hcard : S.card = 2 ^ (k - 1)) (h0 : 0 ∈ S) :
    X * wordPoly (2 ^ (k - 1)) (rot (2 ^ k) S) =
      (X ^ 2 + 1 : R) * wordPoly (2 ^ (k - 1)) S + 1 := by
  set P := 2 ^ k with hP_def
  set m := 2 ^ (k - 1) with hm_def
  have hP_pos : 0 < P := Nat.two_pow_pos k
  have hm_pos : 1 ≤ m := Nat.one_le_two_pow
  unfold wordPoly
  rw [Finset.mul_sum, Finset.mul_sum]
  -- Split LHS at `P - 1 = rotIdx P 0` and RHS at `0`
  change ∑ i ∈ S.image (rotIdx P),
      X * ((X ^ 2 + 1 : R) ^ (m - 1 - cntBefore (rot P S) i) * X ^ i) = _
  rw [Finset.sum_image ((rotIdx_injOn P).mono (by exact_mod_cast hS))]
  rw [← Finset.add_sum_erase S _ h0, ← Finset.add_sum_erase S _ h0]
  -- Evaluate the `0` term on LHS
  have hrot0 : rotIdx P 0 = P - 1 := by unfold rotIdx; simp
  have hcnt_rot0 : cntBefore (rot P S) (P - 1) = m - 1 := by
    unfold cntBefore
    have hfilt : (rot P S).filter (· < P - 1) = (rot P S).erase (P - 1) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · intro ⟨hy, hlt⟩; exact ⟨ne_of_lt hlt, hy⟩
      · intro ⟨hne, hy⟩
        have hyP := Finset.mem_range.mp (rot_subset_range hS hy)
        exact ⟨hy, by omega⟩
    have hmemP1 : P - 1 ∈ rot P S := Finset.mem_image.mpr ⟨0, h0, hrot0⟩
    rw [hfilt, Finset.card_erase_of_mem hmemP1, rot_card hS, hcard]
  have hlhs0 : X * ((X ^ 2 + 1 : R) ^ (m - 1 - cntBefore (rot P S) (rotIdx P 0)) * X ^ rotIdx P 0) =
      (X : R) ^ P := by
    rw [hrot0, hcnt_rot0, Nat.sub_self, pow_zero, one_mul, ← pow_succ', Nat.sub_add_cancel hP_pos]
  -- Evaluate the `0` term on RHS
  have hcnt0 : cntBefore S 0 = 0 := by unfold cntBefore; simp
  have hrhs0 : (X ^ 2 + 1 : R) * ((X ^ 2 + 1 : R) ^ (m - 1 - cntBefore S 0) * X ^ 0) + 1 =
      (X : R) ^ P := by
    rw [hcnt0, Nat.sub_zero, pow_zero, mul_one, ← pow_succ', Nat.sub_add_cancel hm_pos,
      M_pow_two_pow k hk, add_assoc, char_two_add_self, add_zero]
  -- Match the remaining `i ∈ S.erase 0` terms
  have hrest : ∑ i ∈ S.erase 0,
      X * ((X ^ 2 + 1 : R) ^ (m - 1 - cntBefore (rot P S) (rotIdx P i)) * X ^ rotIdx P i) =
      ∑ i ∈ S.erase 0,
        (X ^ 2 + 1 : R) * ((X ^ 2 + 1 : R) ^ (m - 1 - cntBefore S i) * X ^ i) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
    have hrot : rotIdx P i = i - 1 := by unfold rotIdx; simp [hi0]
    have hcnt : cntBefore (rot P S) (i - 1) + 1 = cntBefore S i := by
      unfold cntBefore
      have himg : (rot P S).filter (· < i - 1) = ((S.filter (· < i)).erase 0).image (rotIdx P) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase, rot]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hlt⟩
          have hx0 : x ≠ 0 := by
            intro h; subst h; unfold rotIdx at hlt; simp at hlt
            have hiP := Finset.mem_range.mp (hS hiS); omega
          refine ⟨x, ⟨hx0, hx, ?_⟩, rfl⟩
          unfold rotIdx at hlt; simp [hx0] at hlt; omega
        · rintro ⟨x, ⟨hx0, hx, hlt⟩, rfl⟩
          refine ⟨⟨x, hx, rfl⟩, ?_⟩
          unfold rotIdx; simp [hx0]; omega
      have h0mem : 0 ∈ S.filter (· < i) := Finset.mem_filter.mpr ⟨h0, by omega⟩
      have hcard_img := Finset.card_image_of_injOn
        ((rotIdx_injOn P).mono (by exact_mod_cast ((Finset.erase_subset 0 _).trans (Finset.filter_subset (· < i) S)).trans hS))
      rw [himg, hcard_img, Finset.card_erase_of_mem h0mem]
      have hpos : 0 < (S.filter (· < i)).card := Finset.card_pos.mpr ⟨0, h0mem⟩
      omega
    have hcnt_lt : cntBefore S i < m := by rw [← hcard]; exact cntBefore_lt_card hiS
    have hexp : m - 1 - cntBefore (rot P S) (i - 1) = (m - 1 - cntBefore S i) + 1 := by omega
    rw [hrot, hexp, pow_succ']
    have hX : X * X ^ (i - 1) = (X : R) ^ i := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    calc
      X * ((X ^ 2 + 1 : R) * (X ^ 2 + 1 : R) ^ (m - 1 - cntBefore S i) * X ^ (i - 1))
          = (X ^ 2 + 1 : R) * ((X ^ 2 + 1 : R) ^ (m - 1 - cntBefore S i) * (X * X ^ (i - 1))) := by ring
      _ = (X ^ 2 + 1 : R) * ((X ^ 2 + 1 : R) ^ (m - 1 - cntBefore S i) * X ^ i) := by rw [hX]
  rw [hlhs0, hrest]
  calc
    (X : R) ^ P + ∑ i ∈ S.erase 0, (X ^ 2 + 1 : R) * ((X ^ 2 + 1 : R) ^ (m - 1 - cntBefore S i) * X ^ i)
        = ((X ^ 2 + 1 : R) * ((X ^ 2 + 1 : R) ^ (m - 1 - cntBefore S 0) * X ^ 0) + 1) +
            ∑ i ∈ S.erase 0, (X ^ 2 + 1 : R) * ((X ^ 2 + 1 : R) ^ (m - 1 - cntBefore S i) * X ^ i) := by
          rw [hrhs0]
    _ = _ := by ring

/-- One step of `CL5` on `unpolyAux (2*P) (wordPoly m S)` shifts `S` by `rot P` and reads `0 ∈ S`. -/
lemma CL5_unpoly_wordPoly {k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ}
    (hS : S ⊆ Finset.range (2 ^ k)) (hcard : S.card = 2 ^ (k - 1)) :
    let n := unpolyAux (2 * 2 ^ k) (wordPoly (2 ^ (k - 1)) S)
    (n % 2 = 1 ↔ 0 ∈ S) ∧
    CL5 n = unpolyAux (2 * 2 ^ k) (wordPoly (2 ^ (k - 1)) (rot (2 ^ k) S)) := by
  set P := 2 ^ k with hP_def
  set m := 2 ^ (k - 1) with hm_def
  have h2m : 2 * m = P := by
    cases k with
    | zero => omega
    | succ k' => simp [P, m, pow_succ']
  have hP_pos : 0 < P := Nat.two_pow_pos k
  set n := unpolyAux (2 * P) (wordPoly m S) with hn_def
  set n' := unpolyAux (2 * P) (wordPoly m (rot P S)) with hn'_def
  have hpn : poly n = wordPoly m S :=
    poly_unpolyAux (2 * P) _ (Or.inr (wordPoly_natDegree_lt h2m hP_pos hS))
  have hpn' : poly n' = wordPoly m (rot P S) :=
    poly_unpolyAux (2 * P) _ (Or.inr (wordPoly_natDegree_lt h2m hP_pos (rot_subset_range hS)))
  by_cases h0 : 0 ∈ S
  · have hstep_poly : X * poly n' = poly 5 * poly n + 1 := by
      rw [hpn, hpn', poly_five]
      exact X_mul_wordPoly_rot_odd hk hS hcard h0
    have hc0 := congrArg (fun p : R => p.coeff 0) hstep_poly
    have hn_odd : n % 2 = 1 := by
      have h50 : (poly 5).coeff 0 = 1 := by rw [poly_five]; simp
      have h1 : (n : ZMod 2) + 1 = 0 := by
        simpa [coeff_zero, h50] using hc0.symm
      have h2 : (n : ZMod 2) = 1 := by
        have := congrArg (· + (1 : ZMod 2)) h1
        simpa [add_assoc, CharTwo.add_self_eq_zero] using this
      exact parity_eq h2
    refine ⟨by simp [h0, hn_odd], ?_⟩
    rw [CL5_eq_CLG5]
    apply poly_inj
    apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
    rw [step_odd (by norm_num) hn_odd, ← hstep_poly]
  · have hstep_poly : X * poly n' = poly n := by
      rw [hpn, hpn']
      exact X_mul_wordPoly_rot_even hS h0
    have hc0 := congrArg (fun p : R => p.coeff 0) hstep_poly
    have hn_even : n % 2 = 0 := by
      have h2 : (n : ZMod 2) = 0 := by simpa [coeff_zero] using hc0.symm
      exact parity_eq h2
    refine ⟨by simp [h0, hn_even], ?_⟩
    rw [CL5_eq_CLG5]
    apply poly_inj
    apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ZMod 2))
    rw [step_even hn_even, ← hstep_poly]

lemma CL5_iter_unpoly_wordPoly {k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ}
    (hS : S ⊆ Finset.range (2 ^ k)) (hcard : S.card = 2 ^ (k - 1)) :
    ∀ t : ℕ, CL5^[t] (unpolyAux (2 * 2 ^ k) (wordPoly (2 ^ (k - 1)) S)) =
      unpolyAux (2 * 2 ^ k) (wordPoly (2 ^ (k - 1)) ((rot (2 ^ k))^[t] S))
  | 0 => rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      CL5_iter_unpoly_wordPoly hk hS hcard t]
    have hSt := rot_iter_subset hS t
    have hct : ((rot (2 ^ k))^[t] S).card = 2 ^ (k - 1) := by
      clear hSt
      induction t with
      | zero => exact hcard
      | succ t' ih =>
        rw [Function.iterate_succ_apply', rot_card (rot_iter_subset hS t'), ih]
    exact (CL5_unpoly_wordPoly hk hSt hct).2

/-- Unrolling `t` steps of `CL5` in `GF(2)[X]`. -/
lemma iter_CL5_poly (n : ℕ) : ∀ t : ℕ,
    X ^ t * poly (CL5^[t] n) =
      (X ^ 2 + 1 : R) ^ (oddCnt 5 n t) * poly n +
        ∑ i ∈ (Finset.range t).filter (fun i => CL5^[i] n % 2 = 1),
          (X ^ 2 + 1 : R) ^ (oddCnt 5 n t - 1 - oddCnt 5 n i) * X ^ i
  | 0 => by simp [oddCnt]
  | t + 1 => by
    have ih := iter_CL5_poly n t
    rw [Function.iterate_succ_apply']
    have hodd_step : oddCnt 5 n (t + 1) = oddCnt 5 n t + if CL5^[t] n % 2 = 1 then 1 else 0 := by
      unfold oddCnt
      rw [Finset.range_add_one, Finset.filter_insert, CL5_iter_eq]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · simp
    rcases Nat.mod_two_eq_zero_or_one (CL5^[t] n) with he | ho
    · have hstep : X * poly (CL5 (CL5^[t] n)) = poly (CL5^[t] n) := by
        rw [CL5_eq_CLG5]; exact step_even he
      have hne1 : ¬ (CL5^[t] n % 2 = 1) := by omega
      rw [hodd_step, ite_eq_right hne1, add_zero, Finset.range_add_one, Finset.filter_insert,
        ite_eq_right hne1]
      calc
        X ^ (t + 1) * poly (CL5 (CL5^[t] n))
            = X ^ t * (X * poly (CL5 (CL5^[t] n))) := by ring
        _ = X ^ t * poly (CL5^[t] n) := by rw [hstep]
        _ = _ := ih
    · have hstep : X * poly (CL5 (CL5^[t] n)) = (X ^ 2 + 1 : R) * poly (CL5^[t] n) + 1 := by
        rw [CL5_eq_CLG5, ← poly_five]; exact step_odd (by norm_num) ho
      rw [hodd_step, ite_eq_left ho, Finset.range_add_one, Finset.filter_insert, ite_eq_left ho,
        Finset.sum_insert (by simp)]
      have hsub_t : oddCnt 5 n t + 1 - 1 - oddCnt 5 n t = 0 := by omega
      have hsum_eq :
          (X ^ 2 + 1 : R) * ∑ i ∈ (Finset.range t).filter (fun i => CL5^[i] n % 2 = 1),
              (X ^ 2 + 1 : R) ^ (oddCnt 5 n t - 1 - oddCnt 5 n i) * X ^ i =
          ∑ i ∈ (Finset.range t).filter (fun i => CL5^[i] n % 2 = 1),
              (X ^ 2 + 1 : R) ^ (oddCnt 5 n t + 1 - 1 - oddCnt 5 n i) * X ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hi_lt : i < t := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hi_odd : (CLG 5)^[i] n % 2 = 1 := by
          rw [← CL5_iter_eq]; exact (Finset.mem_filter.mp hi).2
        have hcnt_lt : oddCnt 5 n i < oddCnt 5 n t := by
          unfold oddCnt
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))]
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, hi_odd⟩, by simp⟩
        have hexp : oddCnt 5 n t + 1 - 1 - oddCnt 5 n i = (oddCnt 5 n t - 1 - oddCnt 5 n i) + 1 := by
          omega
        rw [hexp, pow_succ']; ring
      calc
        X ^ (t + 1) * poly (CL5 (CL5^[t] n))
            = X ^ t * (X * poly (CL5 (CL5^[t] n))) := by ring
        _ = X ^ t * ((X ^ 2 + 1 : R) * poly (CL5^[t] n) + 1) := by rw [hstep]
        _ = (X ^ 2 + 1 : R) * (X ^ t * poly (CL5^[t] n)) + X ^ t := by ring
        _ = (X ^ 2 + 1 : R) * ((X ^ 2 + 1 : R) ^ (oddCnt 5 n t) * poly n +
              ∑ i ∈ (Finset.range t).filter (fun i => CL5^[i] n % 2 = 1),
                (X ^ 2 + 1 : R) ^ (oddCnt 5 n t - 1 - oddCnt 5 n i) * X ^ i) + X ^ t := by
              rw [ih]
        _ = (X ^ 2 + 1 : R) ^ (oddCnt 5 n t + 1) * poly n +
              (X ^ 2 + 1 : R) * (∑ i ∈ (Finset.range t).filter (fun i => CL5^[i] n % 2 = 1),
                (X ^ 2 + 1 : R) ^ (oddCnt 5 n t - 1 - oddCnt 5 n i) * X ^ i) + X ^ t := by
              rw [pow_succ']; ring
        _ = (X ^ 2 + 1 : R) ^ (oddCnt 5 n t + 1) * poly n +
              ((X ^ 2 + 1 : R) ^ (oddCnt 5 n t + 1 - 1 - oddCnt 5 n t) * X ^ t +
              ∑ i ∈ (Finset.range t).filter (fun i => CL5^[i] n % 2 = 1),
                (X ^ 2 + 1 : R) ^ (oddCnt 5 n t + 1 - 1 - oddCnt 5 n i) * X ^ i) := by
              rw [hsum_eq, hsub_t, pow_zero, one_mul]; ring

end Collatz.P.S0506Aux

open Polynomial Collatz.D.CarryLessFamily Collatz.D.CarryLessGeneral
open Collatz.P.S0125Aux Collatz.P.S0365Aux Collatz.P.S0506Aux in
theorem Collatz.P.S0506 : Collatz.S.S0506 := by
  intro k hk
  set P := 2 ^ k with hP_def
  set m := 2 ^ (k - 1) with hm_def
  have h2m : 2 * m = P := by
    cases k with
    | zero => omega
    | succ k' => simp [P, m, pow_succ']
  have h2P : 2 ^ (k + 1) = 2 * P := by rw [pow_succ']
  have hP_pos : 0 < P := Nat.two_pow_pos k
  have hm_pos : 1 ≤ m := Nat.one_le_two_pow
  rw [h2P]
  conv_rhs => rw [← Finset.card_range P, ← Finset.card_powersetCard m (Finset.range P)]
  refine Finset.card_bij (fun n _ => (Finset.range P).filter (fun i => CL5^[i] n % 2 = 1))
    ?_ ?_ ?_
  · -- Maps into powersetCard m (range P)
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨_, hpos, hcyc⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    have hdeg := (CLG_iter_deg (m := 5) (by norm_num) (by norm_num) n hpos P).2
    rw [← CL5_iter_eq, hcyc, poly_five] at hdeg
    have h5deg : (X ^ 2 + 1 : R).natDegree = 2 := by
      have hlt : (1 : R).natDegree < (X ^ 2 : R).natDegree := by simp
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    rw [h5deg] at hdeg
    have hcnt : ((Finset.range P).filter (fun i => CL5^[i] n % 2 = 1)).card = oddCnt 5 n P := by
      unfold oddCnt
      congr 1; ext i; simp [CL5_iter_eq]
    omega
  · -- Injective
    intro n₁ hn₁ n₂ hn₂ heq
    have hpoly_eq : ∀ n, 0 < n → CL5^[P] n = n →
        poly n = wordPoly m ((Finset.range P).filter (fun i => CL5^[i] n % 2 = 1)) := by
      intro n hpos hcyc
      have hdeg := (CLG_iter_deg (m := 5) (by norm_num) (by norm_num) n hpos P).2
      rw [← CL5_iter_eq, hcyc, poly_five] at hdeg
      have h5deg : (X ^ 2 + 1 : R).natDegree = 2 := by
        have hlt : (1 : R).natDegree < (X ^ 2 : R).natDegree := by simp
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      rw [h5deg] at hdeg
      have hoddP : oddCnt 5 n P = m := by omega
      have hunr := iter_CL5_poly n P
      rw [hcyc, hoddP] at hunr
      have hS_eq : ∑ i ∈ (Finset.range P).filter (fun i => CL5^[i] n % 2 = 1),
            (X ^ 2 + 1 : R) ^ (m - 1 - oddCnt 5 n i) * X ^ i =
          wordPoly m ((Finset.range P).filter (fun i => CL5^[i] n % 2 = 1)) := by
        unfold wordPoly
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hiP := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hcnt_eq : oddCnt 5 n i = cntBefore ((Finset.range P).filter (fun j => CL5^[j] n % 2 = 1)) i := by
          unfold oddCnt cntBefore
          congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_range, CL5_iter_eq]
          constructor
          · intro ⟨hj, ho⟩; exact ⟨⟨lt_trans hj hiP, ho⟩, hj⟩
          · intro ⟨⟨_, ho⟩, hj⟩; exact ⟨hj, ho⟩
        rw [hcnt_eq]
      rw [hS_eq] at hunr
      have h1 : (X ^ P + (X ^ 2 + 1 : R) ^ m) = 1 := by
        rw [M_pow_two_pow k hk, ← add_assoc, char_two_add_self, zero_add]
      calc
        poly n = (X ^ P + (X ^ 2 + 1 : R) ^ m) * poly n := by rw [h1, one_mul]
        _ = X ^ P * poly n + (X ^ 2 + 1 : R) ^ m * poly n := by ring
        _ = ((X ^ 2 + 1 : R) ^ m * poly n +
              wordPoly m ((Finset.range P).filter (fun i => CL5^[i] n % 2 = 1))) +
            (X ^ 2 + 1 : R) ^ m * poly n := by rw [hunr]
        _ = ((X ^ 2 + 1 : R) ^ m * poly n + (X ^ 2 + 1 : R) ^ m * poly n) +
            wordPoly m ((Finset.range P).filter (fun i => CL5^[i] n % 2 = 1)) := by ring
        _ = wordPoly m ((Finset.range P).filter (fun i => CL5^[i] n % 2 = 1)) := by
            rw [char_two_add_self, zero_add]
    rcases Finset.mem_filter.mp hn₁ with ⟨_, hpos₁, hcyc₁⟩
    rcases Finset.mem_filter.mp hn₂ with ⟨_, hpos₂, hcyc₂⟩
    apply poly_inj
    rw [hpoly_eq n₁ hpos₁ hcyc₁, hpoly_eq n₂ hpos₂ hcyc₂, heq]
  · -- Surjective
    intro S hS_mem
    rcases Finset.mem_powersetCard.mp hS_mem with ⟨hS, hcard⟩
    refine ⟨unpolyAux (2 * P) (wordPoly m S), ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨unpolyAux_lt (2 * P) _, ?_, ?_⟩
      · by_contra h0
        have heq0 : unpolyAux (2 * P) (wordPoly m S) = 0 := by omega
        have hp := poly_unpolyAux (2 * P) (wordPoly m S)
          (Or.inr (wordPoly_natDegree_lt h2m hP_pos hS))
        rw [heq0, poly_zero] at hp
        exact wordPoly_ne_zero hm_pos hcard hp.symm
      · rw [CL5_iter_unpoly_wordPoly hk hS hcard P, rot_iter_self hP_pos hS]
    · ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ⟨htP, hodd⟩
        rw [CL5_iter_unpoly_wordPoly hk hS hcard t] at hodd
        have hSt := rot_iter_subset hS t
        have hct : ((rot P)^[t] S).card = m := (rot_iter_card hS t).trans hcard
        have h0in := (CL5_unpoly_wordPoly hk hSt hct).1.mp hodd
        rw [mem_rot_iter_iff hP_pos hS t 0 hP_pos, zero_add, Nat.mod_eq_of_lt htP] at h0in
        exact h0in
      · intro htS
        have htP := Finset.mem_range.mp (hS htS)
        refine ⟨htP, ?_⟩
        rw [CL5_iter_unpoly_wordPoly hk hS hcard t]
        have hSt := rot_iter_subset hS t
        have hct : ((rot P)^[t] S).card = m := (rot_iter_card hS t).trans hcard
        apply (CL5_unpoly_wordPoly hk hSt hct).1.mpr
        rw [mem_rot_iter_iff hP_pos hS t 0 hP_pos, zero_add, Nat.mod_eq_of_lt htP]
        exact htS
