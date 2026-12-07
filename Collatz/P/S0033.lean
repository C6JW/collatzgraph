import Collatz.S.S0033
import Collatz.P.S0011
import Mathlib.Algebra.Tropical.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Collatz.P.S0033Aux

open Collatz.D.MixedSRS Matrix

abbrev Rule := List Sym × List Sym
abbrev Square (d : ℕ) (R : Type) := Matrix (Fin (d + 1)) (Fin (d + 1)) R
abbrev Tables (d : ℕ) (R : Type) := Sym → Square d R

section OrderedMatrices

variable {d : ℕ} {R : Type} [Semiring R]
variable (table : Tables d R)

def product : List Sym → Square d R
  | [] => 1
  | c :: w => table c * product w

def value : List Sym → Fin (d + 1) → R
  | [] => fun _ => 1
  | c :: w => table c *ᵥ value w

theorem value_append (w tail : List Sym) :
    value table (w ++ tail) = product table w *ᵥ value table tail := by
  induction w with
  | nil => simp [product]
  | cons c w ih => simp [product, value, ih, Matrix.mulVec_mulVec]

/-- Sum the first coordinates of the suffixes beginning at a leading marker.
This converts strict comparisons at a leading marker into strict comparisons
inside arbitrary left contexts. -/
def score (rank : R → ℕ) : List Sym → ℕ
  | [] => 0
  | c :: w => score rank w + if c = Sym.L then rank (value table (c :: w) 0) else 0

theorem score_without_marker (rank : R → ℕ) (w tail : List Sym) (h : Sym.L ∉ w) :
    score table rank (w ++ tail) = score table rank tail := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have hc : c ≠ Sym.L := fun e => h (e ▸ List.mem_cons_self ..)
    have hw : Sym.L ∉ w := fun e => h (List.mem_cons_of_mem _ e)
    simp [score, hc, ih hw]

theorem score_one_marker (rank : R → ℕ) (w tail : List Sym) (h : Sym.L ∉ w.tail) :
    score table rank (w ++ tail) = score table rank tail +
      if w.head? = some Sym.L then rank (value table (w ++ tail) 0) else 0 := by
  cases w with
  | nil => simp
  | cons c w =>
    simp [score, score_without_marker table rank w tail h]

variable [PartialOrder R] [AddLeftMono R] [MulLeftMono R] [MulRightMono R]

theorem apply_mono {A B : Square d R} {x y : Fin (d + 1) → R}
    (hM : ∀ i j, A i j ≤ B i j) (hx : ∀ j, x j ≤ y j) (i : Fin (d + 1)) :
    (A *ᵥ x) i ≤ (B *ᵥ y) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ =>
    (mul_le_mul_left (hM i j) (x j)).trans (mul_le_mul_right (hx j) (B i j))

def Weak (r : Rule) : Prop :=
  ∀ i j, product table r.2 i j ≤ product table r.1 i j

instance [decLe : DecidableLE R] (r : Rule) : Decidable (Weak table r) :=
  @Nat.decidableForallFin (d + 1) _ fun i =>
    @Nat.decidableForallFin (d + 1) _ fun j =>
      decLe (product table r.2 i j) (product table r.1 i j)

theorem score_prefix (rank : R → ℕ) (hm : Monotone rank) (pre u v : List Sym)
    (h : ∀ j, value table v j ≤ value table u j) :
    score table rank (pre ++ v) + score table rank u ≤
    score table rank (pre ++ u) + score table rank v := by
  induction pre with
  | nil => simp [Nat.add_comm]
  | cons c pre ih =>
    have hc : rank (value table ((c :: pre) ++ v) 0) ≤
        rank (value table ((c :: pre) ++ u) 0) := by
      rw [value_append, value_append]
      exact hm (apply_mono (fun _ _ => le_rfl) h 0)
    by_cases he : c = Sym.L <;> simp only [List.cons_append, score, he, ite_true, ite_false] at *
      <;> omega

def Leads (w : List Sym) : Prop := w.head? = some Sym.L

instance (w : List Sym) : Decidable (Leads w) := by unfold Leads; infer_instance

def MarkerShape (r : Rule) : Prop :=
  (Leads r.1 ↔ Leads r.2) ∧ Sym.L ∉ r.1.tail ∧ Sym.L ∉ r.2.tail

instance (r : Rule) : Decidable (MarkerShape r) := by unfold MarkerShape; infer_instance

theorem relative {rules rest : List Rule} (rank : R → ℕ) (hRank : StrictMono rank)
    (weak : ∀ r ∈ rules, MarkerShape r ∧ Weak table r)
    (strict : ∀ r ∈ rules, r ∉ rest → Leads r.1 ∧
      ∀ tail, value table (r.2 ++ tail) 0 < value table (r.1 ++ tail) 0)
    (hRest : Terminating rest) : Terminating rules := by
  classical
  rintro ⟨seq, steps⟩
  let level := fun i => score table rank (seq i)
  have changeLevel : ∀ i, level (i + 1) ≤ level i ∧
      (level (i + 1) = level i → Step rest (seq i) (seq (i + 1))) := by
    intro i
    obtain ⟨pre, tail, r, hr, old, new⟩ := steps i
    obtain ⟨⟨heads, hleft, hright⟩, hweak⟩ := weak r hr
    have hv : ∀ j, value table (r.2 ++ tail) j ≤ value table (r.1 ++ tail) j := by
      intro j
      rw [value_append, value_append]
      exact apply_mono hweak (fun _ => le_rfl) j
    have hp := score_prefix table rank hRank.monotone pre (r.1 ++ tail) (r.2 ++ tail) hv
    have hl := score_one_marker table rank r.1 tail hleft
    have hs := score_one_marker table rank r.2 tail hright
    have hlocal : score table rank (r.2 ++ tail) ≤ score table rank (r.1 ++ tail) := by
      rw [hl, hs]
      by_cases h : Leads r.1
      · simp only [show r.1.head? = some Sym.L from h, show r.2.head? = some Sym.L from heads.mp h, ite_true]
        exact Nat.add_le_add_left (hRank.monotone (hv 0)) _
      · simp only [show r.1.head? ≠ some Sym.L from h,
          show r.2.head? ≠ some Sym.L from mt heads.mpr h, ite_false, le_refl]
    have hle : score table rank (pre ++ (r.2 ++ tail)) ≤
        score table rank (pre ++ (r.1 ++ tail)) := by omega
    have levelEq : level (i + 1) = score table rank (pre ++ (r.2 ++ tail)) ∧
        level i = score table rank (pre ++ (r.1 ++ tail)) := by
      constructor <;> simp [level, new, old, List.append_assoc]
    refine ⟨by rw [levelEq.1, levelEq.2]; exact hle, fun he => ⟨pre, tail, r, ?_, old, new⟩⟩
    by_contra hmem
    obtain ⟨hhead, hlt⟩ := strict r hr hmem
    have hd := hRank (hlt tail)
    rw [levelEq.1, levelEq.2] at he
    simp only [show r.1.head? = some Sym.L from hhead,
      show r.2.head? = some Sym.L from heads.mp hhead, ite_true] at hl hs
    omega
  have levelAntitone : Antitone level := antitone_nat_of_succ_le fun i => (changeLevel i).1
  have existsLevel : ∃ n : ℕ, ∃ i, level i = n := ⟨level 0, 0, rfl⟩
  obtain ⟨start, hstart⟩ := Nat.find_spec existsLevel
  have stable : ∀ i, start ≤ i → level i = Nat.find existsLevel := fun i hi =>
    le_antisymm ((levelAntitone hi).trans_eq hstart) (Nat.find_min' existsLevel ⟨i, rfl⟩)
  apply hRest
  refine ⟨fun j => seq (start + j), fun j => ?_⟩
  have h := (changeLevel (start + j)).2
    ((stable _ (by omega)).trans (stable _ (by omega)).symm)
  simpa only [Nat.add_assoc] using h

end OrderedMatrices

def checked (rules : List Rule) (p : Rule → Prop) [DecidablePred p] : Bool :=
  rules.all fun r => decide (p r)

theorem of_checked {rules : List Rule} {p : Rule → Prop} [DecidablePred p]
    (h : checked rules p = true) {r : Rule} (hr : r ∈ rules) : p r :=
  of_decide_eq_true (List.all_eq_true.mp h r hr)

section Weights

variable {d : ℕ} {R : Type} [Semiring R] [Preorder R]
variable [AddLeftMono R] [MulLeftMono R] [MulRightMono R]

theorem one_le_coordinate (A : Square d R) (x : Fin (d + 1) → R) (i j : Fin (d + 1))
    (hn : ∀ a : R, 0 ≤ a) (hA : 1 ≤ A i j) (hx : 1 ≤ x j) : 1 ≤ (A *ᵥ x) i := by
  calc
    1 = 1 * 1 := (one_mul _).symm
    _ ≤ A i j * x j := (mul_le_mul_left hA _).trans (mul_le_mul_right hx _)
    _ ≤ (A *ᵥ x) i := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.single_le_sum (fun k _ => hn (A i k * x k)) (Finset.mem_univ j)

end Weights

section Natural

variable {d : ℕ} (table : Tables d ℕ)

theorem natural_last (h : ∀ c, 1 ≤ table c (Fin.last d) (Fin.last d)) (w : List Sym) :
    1 ≤ value table w (Fin.last d) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    exact one_le_coordinate _ _ _ _ (fun _ => Nat.zero_le _) (h c) ih

theorem naturalCertificate {rules rest : List Rule}
    (h : ∀ c, 1 ≤ table c (Fin.last d) (Fin.last d))
    (cert : checked rules (fun r => MarkerShape r ∧ Weak table r ∧
      (r ∈ rest ∨ (Leads r.1 ∧ product table r.2 0 (Fin.last d) <
        product table r.1 0 (Fin.last d)))) = true)
    (hRest : Terminating rest) : Terminating rules := by
  apply relative table id strictMono_id _ _ hRest
  · intro r hr
    exact ⟨(of_checked cert hr).1, (of_checked cert hr).2.1⟩
  · intro r hr hout
    obtain ⟨hleft, hstrict⟩ := (of_checked cert hr).2.2.resolve_left hout
    refine ⟨hleft, fun tail => ?_⟩
    rw [value_append, value_append]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_lt_sum (fun k _ => Nat.mul_le_mul_right _ ((of_checked cert hr).2.1 0 k))
      ⟨Fin.last d, Finset.mem_univ _, Nat.mul_lt_mul_of_pos_right hstrict
        (natural_last table h tail)⟩

end Natural

-- Dualize both orders so the available min-plus semiring represents max-plus.
abbrev Arctic := (MinTropical (WithTop ℕᵒᵈ))ᵒᵈ

/-- The code 0 denotes minus infinity. Finite weight n has code n + 1. -/
def arctic (M : Square d ℕ) : Square d Arctic :=
  fun i j => match M i j with
    | 0 => 0
    | n + 1 => OrderDual.toDual (MinTropical.trop (↑(OrderDual.toDual n) : WithTop ℕᵒᵈ))

def arcticRank (z : Arctic) : ℕ :=
  match MinTropical.untrop (OrderDual.ofDual z) with
  | (none : Option ℕᵒᵈ) => 0
  | some n => (OrderDual.ofDual n) + 1

theorem arcticRank_strict : StrictMono arcticRank := by
  intro a b h
  change MinTropical.untrop (OrderDual.ofDual b) < MinTropical.untrop (OrderDual.ofDual a) at h
  unfold arcticRank
  generalize MinTropical.untrop (OrderDual.ofDual a) = x at h ⊢
  generalize MinTropical.untrop (OrderDual.ofDual b) = y at h ⊢
  cases x <;> cases y <;> simp_all

theorem arctic_nonnegative (x : Arctic) : 0 ≤ x :=
  MinTropical.le_zero (OrderDual.ofDual x)

theorem arctic_mul_strict {a b x : Arctic} (h : a < b) (hx : x ≠ 0) : a * x < b * x := by
  have hf : MinTropical.untrop (OrderDual.ofDual x) ≠ ⊤ := fun e =>
    hx (MinTropical.untrop_injective e)
  exact WithTop.add_lt_add_right hf h

theorem arctic_sum_strict {ι : Type} (s : Finset ι) (f g : ι → Arctic)
    (hpos : 0 < ∑ i ∈ s, f i) (h : ∀ i ∈ s, f i = 0 ∨ f i < g i) :
    ∑ i ∈ s, f i < ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hpos
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi] at hpos ⊢
    change 0 < max (f i) (∑ j ∈ s, f j) at hpos
    change max (f i) (∑ j ∈ s, f j) < max (g i) (∑ j ∈ s, g j)
    rcases le_total (f i) (∑ j ∈ s, f j) with hf | hf
    · rw [max_eq_right hf] at hpos ⊢
      exact (ih hpos (fun j hj => h j (Finset.mem_insert_of_mem hj))).trans_le (le_max_right _ _)
    · rw [max_eq_left hf] at hpos ⊢
      exact ((h i (Finset.mem_insert_self i s)).resolve_left hpos.ne').trans_le (le_max_left _ _)

section Arctic

variable {d : ℕ} (table : Tables d Arctic)

abbrev Guard : Prop :=
  ∀ c, (1 ≤ table c 0 0 ∨ 1 ≤ table c 0 (Fin.last d)) ∧
    1 ≤ table c (Fin.last d) (Fin.last d)

def StrictRow (r : Rule) : Prop :=
  ∀ k, product table r.2 0 k = 0 ∨ product table r.2 0 k < product table r.1 0 k

instance (r : Rule) : Decidable (StrictRow table r) :=
  @Nat.decidableForallFin (d + 1) _ fun k =>
    inferInstanceAs (Decidable (product table r.2 0 k = 0 ∨
      product table r.2 0 k < product table r.1 0 k))

theorem arctic_first_last (h : Guard table) (w : List Sym) :
    1 ≤ value table w 0 ∧ 1 ≤ value table w (Fin.last d) := by
  induction w with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons c w ih =>
    have hl := one_le_coordinate (table c) (value table w) _ _ arctic_nonnegative (h c).2 ih.2
    rcases (h c).1 with hc | hc
    · exact ⟨one_le_coordinate _ _ _ _ arctic_nonnegative hc ih.1, hl⟩
    · exact ⟨one_le_coordinate _ _ _ _ arctic_nonnegative hc ih.2, hl⟩

theorem arcticCertificate {rules rest : List Rule} (guard : Guard table)
    (cert : checked rules (fun r => MarkerShape r ∧ Weak table r ∧
      (r ∈ rest ∨ (Leads r.1 ∧ StrictRow table r))) = true)
    (hRest : Terminating rest) : Terminating rules := by
  apply relative table arcticRank arcticRank_strict _ _ hRest
  · intro r hr
    exact ⟨(of_checked cert hr).1, (of_checked cert hr).2.1⟩
  · intro r hr hout
    obtain ⟨hleft, hstrict⟩ := (of_checked cert hr).2.2.resolve_left hout
    refine ⟨hleft, fun tail => ?_⟩
    have hpos : 0 < value table (r.2 ++ tail) 0 :=
      (show (0 : Arctic) < 1 from by decide).trans_le (arctic_first_last table guard _).1
    rw [value_append, value_append]
    rw [value_append] at hpos
    simp only [Matrix.mulVec, dotProduct] at hpos ⊢
    apply arctic_sum_strict _ _ _ hpos
    intro k _
    by_cases hk : value table tail k = 0
    · simp [hk]
    · rcases hstrict k with he | hlt
      · simp [he]
      · exact Or.inr (arctic_mul_strict hlt hk)

end Arctic

/-- Erase the indicated leading-digit rules after the initial single deletion. -/
def remaining (i : ℕ) (removed : List ℕ) : List Rule :=
  (rulesAll.eraseIdx i).filter fun r => !(removed.any fun j => rulesB[j]? == some r)

theorem base {rules : List Rule} (h : checked rules (· ∈ rulesA ++ rulesD) = true) :
    Terminating rules := by
  rintro ⟨seq, steps⟩
  apply Collatz.P.S0011.2
  refine ⟨seq, fun i => ?_⟩
  obtain ⟨pre, tail, rule, hm, p, q⟩ := steps i
  exact ⟨pre, tail, rule, of_checked h hm, p, q⟩

/- Matrix data from the companion artifact to Yolcu–Aaronson–Heule, §4.3,
   proofs/collatz-T-01.log through proofs/collatz-T-11.log, revision
   8937dfb7de63a927477708b5cbec85d04a2c6cd8 of emreyolcu/rewriting-collatz.
   The last row and column encode the affine constant in homogeneous coordinates. -/

def table01 : Tables 3 ℕ
  | .f => !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .t => !![1, 0, 1, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  | .d0 => !![1, 1, 1, 1; 0, 2, 2, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .d1 => !![1, 1, 0, 1; 0, 2, 2, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .d2 => !![1, 0, 0, 1; 0, 2, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  | .L => !![1, 1, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .R => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 1]

def table02 : Tables 1 ℕ
  | .f => !![1, 0; 0, 1]
  | .t => !![1, 0; 0, 1]
  | .d0 => !![1, 1; 0, 1]
  | .d1 => !![1, 1; 0, 1]
  | .d2 => !![1, 1; 0, 1]
  | .L => !![1, 0; 0, 1]
  | .R => !![1, 1; 0, 1]

def table03_1 : Tables 4 ℕ
  | .f => !![0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 1]
  | .t => !![0, 0, 0, 0, 1; 0, 0, 0, 0, 1; 0, 0, 0, 1, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .d0 => !![0, 0, 0, 1, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 0, 1; 0, 0, 0, 0, 1]
  | .d1 => !![1, 0, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 0, 1; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .d2 => !![0, 0, 0, 0, 1; 0, 0, 0, 0, 1; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .L => !![1, 0, 1, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .R => !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]

def table03_2 : Tables 4 ℕ
  | .f => !![0, 0, 0, 0, 1; 1, 0, 0, 1, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 0, 1]
  | .t => !![0, 0, 0, 1, 0; 1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .d0 => !![0, 0, 0, 0, 0; 1, 0, 0, 0, 1; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 0, 1]
  | .d1 => !![0, 0, 0, 0, 1; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
  | .d2 => !![0, 0, 0, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .L => !![0, 1, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .R => !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]

def table03_3 : Tables 4 ℕ
  | .f => !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .t => !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 0, 1]
  | .d0 => !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .d1 => !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .d2 => !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 0, 1]
  | .L => !![0, 0, 0, 1, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .R => !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]

def table04_1 : Tables 1 ℕ
  | .f => !![1, 0; 0, 1]
  | .t => !![1, 0; 0, 1]
  | .d0 => !![2, 2; 0, 1]
  | .d1 => !![1, 0; 0, 1]
  | .d2 => !![1, 0; 0, 1]
  | .L => !![1, 0; 0, 1]
  | .R => !![2, 2; 0, 1]

def table04_2 : Tables 1 ℕ
  | .f => !![1, 0; 0, 1]
  | .t => !![1, 1; 0, 1]
  | .d0 => !![1, 1; 0, 1]
  | .d1 => !![1, 1; 0, 1]
  | .d2 => !![1, 1; 0, 1]
  | .L => !![1, 0; 0, 1]
  | .R => !![0, 0; 0, 1]

def table04_3 : Tables 1 ℕ
  | .f => !![0, 0; 0, 1]
  | .t => !![0, 1; 0, 1]
  | .d0 => !![0, 0; 0, 1]
  | .d1 => !![0, 0; 0, 1]
  | .d2 => !![0, 1; 0, 1]
  | .L => !![1, 0; 0, 1]
  | .R => !![0, 0; 0, 1]

def table05_1 : Tables 1 ℕ
  | .f => !![1, 0; 0, 1]
  | .t => !![1, 0; 0, 1]
  | .d0 => !![1, 1; 0, 1]
  | .d1 => !![1, 1; 0, 1]
  | .d2 => !![1, 0; 0, 1]
  | .L => !![1, 0; 0, 1]
  | .R => !![1, 1; 0, 1]

def table05_2 : Tables 1 ℕ
  | .f => !![0, 0; 0, 1]
  | .t => !![0, 1; 0, 1]
  | .d0 => !![0, 0; 0, 1]
  | .d1 => !![0, 0; 0, 1]
  | .d2 => !![0, 1; 0, 1]
  | .L => !![1, 0; 0, 1]
  | .R => !![0, 0; 0, 1]

def table06_1 : Tables 3 Arctic
  | .f => arctic !![0, 1, 2, 1; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .t => arctic !![0, 1, 2, 2; 0, 1, 2, 2; 1, 0, 2, 2; 0, 0, 0, 1]
  | .d0 => arctic !![1, 0, 0, 2; 0, 1, 2, 2; 0, 0, 0, 0; 0, 0, 0, 1]
  | .d1 => arctic !![2, 1, 3, 3; 1, 2, 3, 2; 0, 0, 0, 0; 0, 0, 0, 1]
  | .d2 => arctic !![2, 1, 2, 2; 0, 1, 2, 2; 1, 1, 2, 2; 0, 0, 0, 1]
  | .L => arctic !![0, 1, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .R => arctic !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]

def table06_2 : Tables 3 Arctic
  | .f => arctic !![1, 0, 0, 0; 2, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1]
  | .t => arctic !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .d0 => arctic !![1, 0, 0, 0; 2, 0, 0, 0; 2, 0, 0, 0; 0, 0, 0, 1]
  | .d1 => arctic !![1, 0, 0, 0; 2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .d2 => arctic !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .L => arctic !![1, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .R => arctic !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]

def table06_3 : Tables 3 Arctic
  | .f => arctic !![1, 0, 0, 0; 0, 1, 1, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .t => arctic !![1, 0, 0, 0; 0, 0, 0, 0; 0, 1, 1, 0; 0, 0, 0, 1]
  | .d0 => arctic !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .d1 => arctic !![1, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .d2 => arctic !![1, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1]
  | .L => arctic !![1, 0, 2, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .R => arctic !![1, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]

def table07_1 : Tables 4 Arctic
  | .f => arctic !![1, 0, 0, 1, 0; 0, 1, 0, 0, 0; 0, 0, 0, 1, 0; 0, 0, 1, 0, 0; 0, 0, 0, 0, 1]
  | .t => arctic !![0, 0, 0, 0, 1; 0, 0, 0, 0, 0; 0, 1, 1, 0, 1; 1, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .d0 => arctic !![0, 1, 1, 0, 1; 0, 0, 0, 0, 0; 0, 1, 1, 0, 0; 0, 1, 0, 1, 0; 0, 0, 0, 0, 1]
  | .d1 => arctic !![0, 0, 0, 0, 1; 0, 0, 0, 0, 0; 1, 0, 1, 0, 0; 0, 1, 1, 0, 1; 0, 0, 0, 0, 1]
  | .d2 => arctic !![1, 0, 0, 0, 1; 0, 0, 0, 0, 0; 2, 1, 0, 1, 2; 1, 0, 0, 1, 0; 0, 0, 0, 0, 1]
  | .L => arctic !![0, 0, 1, 0, 1; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .R => arctic !![0, 0, 0, 0, 1; 0, 0, 0, 0, 2; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]

def table07_2 : Tables 4 Arctic
  | .f => arctic !![1, 0, 1, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .t => arctic !![0, 0, 0, 0, 1; 0, 1, 0, 0, 2; 1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .d0 => arctic !![1, 1, 1, 0, 2; 1, 0, 1, 0, 0; 1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .d1 => arctic !![1, 0, 0, 0, 1; 0, 0, 0, 0, 1; 2, 1, 0, 0, 2; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .d2 => arctic !![1, 0, 0, 0, 1; 2, 0, 2, 0, 2; 0, 0, 1, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .L => arctic !![0, 0, 1, 0, 1; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .R => arctic !![0, 0, 0, 0, 1; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]

def table07_3 : Tables 4 Arctic
  | .f => arctic !![1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .t => arctic !![1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .d0 => arctic !![1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .d1 => arctic !![1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .d2 => arctic !![1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .L => arctic !![1, 0, 0, 2, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .R => arctic !![1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]

def table08_1 : Tables 2 Arctic
  | .f => arctic !![1, 1, 0; 0, 2, 0; 0, 0, 1]
  | .t => arctic !![1, 1, 0; 1, 2, 0; 0, 0, 1]
  | .d0 => arctic !![2, 2, 0; 2, 3, 0; 0, 0, 1]
  | .d1 => arctic !![1, 2, 0; 2, 3, 0; 0, 0, 1]
  | .d2 => arctic !![1, 2, 0; 1, 3, 0; 0, 0, 1]
  | .L => arctic !![1, 0, 0; 0, 0, 0; 0, 0, 1]
  | .R => arctic !![1, 0, 0; 0, 0, 0; 0, 0, 1]

def table08_2 : Tables 2 Arctic
  | .f => arctic !![0, 0, 1; 0, 0, 0; 0, 0, 1]
  | .t => arctic !![0, 0, 1; 0, 0, 1; 0, 0, 1]
  | .d0 => arctic !![0, 0, 1; 0, 0, 0; 0, 0, 1]
  | .d1 => arctic !![0, 0, 1; 0, 0, 0; 0, 0, 1]
  | .d2 => arctic !![0, 0, 1; 0, 0, 1; 0, 0, 1]
  | .L => arctic !![0, 2, 1; 0, 0, 0; 0, 0, 1]
  | .R => arctic !![0, 0, 1; 0, 0, 0; 0, 0, 1]

def table08_3 : Tables 2 Arctic
  | .f => arctic !![1, 0, 0; 0, 2, 0; 0, 0, 1]
  | .t => arctic !![2, 1, 0; 0, 2, 2; 0, 0, 1]
  | .d0 => arctic !![1, 0, 0; 3, 3, 3; 0, 0, 1]
  | .d1 => arctic !![2, 1, 0; 3, 3, 3; 0, 0, 1]
  | .d2 => arctic !![2, 2, 0; 2, 3, 2; 0, 0, 1]
  | .L => arctic !![1, 0, 0; 0, 0, 0; 0, 0, 1]
  | .R => arctic !![0, 0, 1; 0, 0, 0; 0, 0, 1]

def table09_1 : Tables 2 ℕ
  | .f => !![0, 1, 0; 0, 0, 0; 0, 0, 1]
  | .t => !![0, 0, 1; 0, 0, 1; 0, 0, 1]
  | .d0 => !![0, 0, 0; 0, 0, 0; 0, 0, 1]
  | .d1 => !![0, 0, 1; 0, 0, 0; 0, 0, 1]
  | .d2 => !![0, 0, 1; 0, 0, 1; 0, 0, 1]
  | .L => !![1, 0, 0; 0, 0, 0; 0, 0, 1]
  | .R => !![0, 0, 0; 0, 0, 0; 0, 0, 1]

def table09_2 : Tables 2 ℕ
  | .f => !![0, 0, 0; 0, 0, 0; 0, 0, 1]
  | .t => !![0, 0, 0; 0, 0, 1; 0, 0, 1]
  | .d0 => !![0, 0, 0; 0, 0, 0; 0, 0, 1]
  | .d1 => !![0, 0, 0; 0, 0, 0; 0, 0, 1]
  | .d2 => !![0, 0, 0; 0, 0, 1; 0, 0, 1]
  | .L => !![0, 1, 0; 0, 0, 0; 0, 0, 1]
  | .R => !![0, 0, 0; 0, 0, 0; 0, 0, 1]

def table10_1 : Tables 3 ℕ
  | .f => !![0, 0, 0, 1; 2, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 1]
  | .t => !![0, 0, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0; 0, 0, 0, 1]
  | .d0 => !![0, 0, 0, 1; 0, 0, 1, 1; 0, 0, 0, 0; 0, 0, 0, 1]
  | .d1 => !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 1]
  | .d2 => !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .L => !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .R => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]

def table10_2 : Tables 3 ℕ
  | .f => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .t => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 1]
  | .d0 => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .d1 => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .d2 => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 1]
  | .L => !![0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]
  | .R => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1]

def table11_1 : Tables 4 Arctic
  | .f => arctic !![0, 0, 1, 0, 1; 0, 0, 1, 0, 1; 0, 1, 0, 1, 1; 1, 0, 0, 1, 0; 0, 0, 0, 0, 1]
  | .t => arctic !![0, 0, 0, 1, 1; 0, 0, 0, 0, 0; 1, 0, 1, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .d0 => arctic !![0, 0, 0, 0, 1; 0, 0, 0, 1, 1; 1, 0, 0, 1, 0; 1, 1, 1, 1, 2; 0, 0, 0, 0, 1]
  | .d1 => arctic !![1, 1, 1, 1, 2; 0, 1, 0, 1, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .d2 => arctic !![0, 0, 0, 0, 1; 0, 0, 0, 0, 0; 1, 1, 1, 1, 2; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .L => arctic !![1, 2, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .R => arctic !![1, 0, 0, 0, 0; 1, 0, 0, 0, 2; 1, 0, 0, 0, 2; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]

def table11_2 : Tables 4 Arctic
  | .f => arctic !![1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1; 0, 1, 0, 0, 0; 0, 0, 0, 0, 1]
  | .t => arctic !![0, 0, 0, 0, 1; 2, 0, 0, 1, 0; 0, 0, 0, 0, 0; 0, 0, 2, 0, 0; 0, 0, 0, 0, 1]
  | .d0 => arctic !![0, 0, 0, 0, 1; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .d1 => arctic !![0, 0, 0, 0, 1; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 2, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .d2 => arctic !![0, 0, 0, 0, 1; 2, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .L => arctic !![1, 0, 0, 1, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]
  | .R => arctic !![1, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 1]

end Collatz.P.S0033Aux

open Collatz.D.MixedSRS Collatz.P.S0033Aux in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem Collatz.P.S0033 : Collatz.S.S0033 := by
  intro i hi
  change i < 11 at hi
  interval_cases i
  · change Terminating (remaining 0 [])
    apply naturalCertificate table03_1
      (rules := remaining 0 []) (rest := remaining 0 [1])
      (by intro c; cases c <;> decide) (by decide)
    apply naturalCertificate table03_2
      (rules := remaining 0 [1]) (rest := remaining 0 [1, 0])
      (by intro c; cases c <;> decide) (by decide)
    apply naturalCertificate table03_3
      (rules := remaining 0 [1, 0]) (rest := remaining 0 [1, 0, 2])
      (by intro c; cases c <;> decide) (by decide)
    exact base (rules := remaining 0 [1, 0, 2]) (by decide)
  · change Terminating (remaining 1 [])
    apply naturalCertificate table04_1
      (rules := remaining 1 []) (rest := remaining 1 [0])
      (by intro c; cases c <;> decide) (by decide)
    apply naturalCertificate table04_2
      (rules := remaining 1 [0]) (rest := remaining 1 [0, 1])
      (by intro c; cases c <;> decide) (by decide)
    apply naturalCertificate table04_3
      (rules := remaining 1 [0, 1]) (rest := remaining 1 [0, 1, 2])
      (by intro c; cases c <;> decide) (by decide)
    exact base (rules := remaining 1 [0, 1, 2]) (by decide)
  · change Terminating (remaining 2 [])
    apply naturalCertificate table05_1
      (rules := remaining 2 []) (rest := remaining 2 [0, 1])
      (by intro c; cases c <;> decide) (by decide)
    apply naturalCertificate table05_2
      (rules := remaining 2 [0, 1]) (rest := remaining 2 [0, 1, 2])
      (by intro c; cases c <;> decide) (by decide)
    exact base (rules := remaining 2 [0, 1, 2]) (by decide)
  · change Terminating (remaining 3 [])
    apply arcticCertificate table06_1
      (rules := remaining 3 []) (rest := remaining 3 [1])
      (by intro c; cases c <;> decide) (by decide)
    apply arcticCertificate table06_2
      (rules := remaining 3 [1]) (rest := remaining 3 [1, 0])
      (by intro c; cases c <;> decide) (by decide)
    apply arcticCertificate table06_3
      (rules := remaining 3 [1, 0]) (rest := remaining 3 [1, 0, 2])
      (by intro c; cases c <;> decide) (by decide)
    exact base (rules := remaining 3 [1, 0, 2]) (by decide)
  · change Terminating (remaining 4 [])
    apply arcticCertificate table07_1
      (rules := remaining 4 []) (rest := remaining 4 [2])
      (by intro c; cases c <;> decide) (by decide)
    apply arcticCertificate table07_2
      (rules := remaining 4 [2]) (rest := remaining 4 [2, 1])
      (by intro c; cases c <;> decide) (by decide)
    apply arcticCertificate table07_3
      (rules := remaining 4 [2, 1]) (rest := remaining 4 [2, 1, 0])
      (by intro c; cases c <;> decide) (by decide)
    exact base (rules := remaining 4 [2, 1, 0]) (by decide)
  · change Terminating (remaining 5 [])
    apply arcticCertificate table08_1
      (rules := remaining 5 []) (rest := remaining 5 [0])
      (by intro c; cases c <;> decide) (by decide)
    apply arcticCertificate table08_2
      (rules := remaining 5 [0]) (rest := remaining 5 [0, 2])
      (by intro c; cases c <;> decide) (by decide)
    apply arcticCertificate table08_3
      (rules := remaining 5 [0, 2]) (rest := remaining 5 [0, 2, 1])
      (by intro c; cases c <;> decide) (by decide)
    exact base (rules := remaining 5 [0, 2, 1]) (by decide)
  · change Terminating (remaining 6 [])
    apply naturalCertificate table09_1
      (rules := remaining 6 []) (rest := remaining 6 [1])
      (by intro c; cases c <;> decide) (by decide)
    apply naturalCertificate table09_2
      (rules := remaining 6 [1]) (rest := remaining 6 [1, 2])
      (by intro c; cases c <;> decide) (by decide)
    exact base (rules := remaining 6 [1, 2]) (by decide)
  · change Terminating (remaining 7 [])
    apply naturalCertificate table10_1
      (rules := remaining 7 []) (rest := remaining 7 [0])
      (by intro c; cases c <;> decide) (by decide)
    apply naturalCertificate table10_2
      (rules := remaining 7 [0]) (rest := remaining 7 [0, 2])
      (by intro c; cases c <;> decide) (by decide)
    exact base (rules := remaining 7 [0, 2]) (by decide)
  · change Terminating (remaining 8 [])
    apply arcticCertificate table11_1
      (rules := remaining 8 []) (rest := remaining 8 [0])
      (by intro c; cases c <;> decide) (by decide)
    apply arcticCertificate table11_2
      (rules := remaining 8 [0]) (rest := remaining 8 [0, 1])
      (by intro c; cases c <;> decide) (by decide)
    exact base (rules := remaining 8 [0, 1]) (by decide)
  · change Terminating (remaining 9 [])
    apply naturalCertificate table01
      (rules := remaining 9 []) (rest := remaining 9 [0, 1, 2])
      (by intro c; cases c <;> decide) (by decide)
    exact base (rules := remaining 9 [0, 1, 2]) (by decide)
  · change Terminating (remaining 10 [])
    apply naturalCertificate table02
      (rules := remaining 10 []) (rest := remaining 10 [0, 1, 2])
      (by intro c; cases c <;> decide) (by decide)
    exact base (rules := remaining 10 [0, 1, 2]) (by decide)
