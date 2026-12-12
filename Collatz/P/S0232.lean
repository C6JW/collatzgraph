import Collatz.S.S0232
import Collatz.P.S0223

/-!
# A sparse sufficient condition for S0229

For S0232 itself it suffices to observe that, once a trajectory hits
1, it alternates between 1 and 2 (see `never_one`). Here we weaken
the premise. Write X = 2^(16t). Form a finite set `sieve t` by taking
numbers below X divisible by 4 and equal to 23 mod 27, and imposing
the equal-parity test on the first 512(8t+1)+1 pairs.

* `sieve_bound` gives at most 35000 (1.93989184)^(8t) candidates.
  This beats the square-root exponent of the basic parity count.
  The argument works for a finite prefix and is unconditional.
* `obstruction` shows that one positive survivor forces at least
  2^k candidates never reaching 1 in each sieve with t = a+k, for
  some fixed a. Thus even partial Collatz verification on these
  sieves suffices (`sparse_suffices`). There is also an equivalent
  criterion in terms of arbitrary finite prefixes (`finite_test`).

For the lower bound, invert the paired map in two ways. The two
images are disjoint. A height depending on the residue mod 81 gives
strict expansion in inverse sixteenth-root weight. Count the mass
leaving a finite set to allow for possible cycles. For the upper
bound, charge each word for its odd letters and nonoverlapping
blocks of nine even letters. For a fixed endpoint, a short final
run has its length determined modulo nine. The forward and reverse
estimates together permit induction on a smaller range of endpoints.

The gap between these exponents remains open. Nothing here rules
out a survivor unconditionally. For context on preimage counting
for the unrestricted map see Krasikov and Lagarias, arXiv:math/0205002.
-/

namespace Collatz.P.S0232Aux
open Finset Real
noncomputable section
open scoped Classical

def paired (n : ℕ) := ∀ i : ℕ, T^[2*i] n % 2 = T^[2*i+1] n % 2
def val (n i : ℕ) := T^[2*i] n
def num (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => num n i + val n i % 2

lemma shift (n i j : ℕ) : val n (i+j) = val (val n i) j := by
  unfold val
  rw [mul_add,add_comm,Function.iterate_add_apply]

lemma suffix {n : ℕ} (ha : paired n) (i : ℕ) : paired (val n i) := by
  intro j
  have a := ha (i+j)
  rw [mul_add,add_comm (2*i)] at a
  rw [Function.iterate_succ_apply',Function.iterate_add_apply] at a
  rw [Function.iterate_succ_apply']
  exact a

lemma digit {n : ℕ} (a : paired n) : n%4 = 0 ∨ n%4 = 3 := by
  have t : n%2 = T n % 2 := a 0
  rw [T] at t
  split at t <;> omega

lemma positive {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < T^[i] n := by
  induction i with
  | zero => exact hn
  | succ i ih =>
    rw [Function.iterate_succ_apply',T]
    split <;> omega

lemma never_one {n : ℕ} (h : paired n) : ¬ Reaches T n 1 := by
  rintro ⟨i,hi⟩
  have h₂ : T^[i+1] n = 2 := by rw [Function.iterate_succ_apply',hi];rfl
  rcases Nat.mod_two_eq_zero_or_one i with he|ho
  · have a := digit (suffix h (i/2))
    rw [show val n (i/2)=1 by unfold val;rw [show 2*(i/2)=i by omega,hi]] at a
    omega
  · have a := digit (suffix h ((i+1)/2))
    rw [show val n ((i+1)/2)=2 by unfold val;rw [show 2*((i+1)/2)=i+1 by omega,h₂]] at a
    omega

/-! ## The inverse tree of a hypothetical survivor -/

lemma prepend {y : ℕ} (h : y%2=T y%2) (hy : paired (val y 1)) : paired y := by
  rintro (_|i)
  · exact h
  · rw [Nat.mul_succ,show 2*i+2+1=2*i+1+2 by omega,Function.iterate_add_apply,
      Function.iterate_add_apply (m:=2*i+1)]
    exact hy i

lemma four (n : ℕ) : val (4*n) 1=n ∧ (4*n)%2=T (4*n)%2 := by
  have a : T (4*n)=2*n := by rw [T,ite_eq_left (by omega)];omega
  have b : T (2*n)=n := by rw [T,ite_eq_left (by omega)];omega
  change T (T (4*n))=n ∧ _
  rw [a,b]
  omega

lemma fourPow {n : ℕ} (h : paired n) (e : ℕ) : paired (4^e*n) ∧ val (4^e*n) e=n := by
  induction e with
  | zero => simpa [val] using h
  | succ e ih =>
    rw [pow_succ',mul_assoc]
    have a := four (4^e*n)
    constructor
    · exact prepend a.2 (a.1.symm ▸ ih.1)
    · rw [add_comm,shift,a.1]
      exact ih.2

/-- Choose a slot for one inverse odd pair, preserving the
condition that another such pair can be inserted later. -/
lemma slot {n : ℕ} (h : n%3=2) :
    ∃ e : ℕ, 1 ≤ e ∧ e ≤ 9 ∧ (4^e*n)%27=23 ∧
        (n%9=2 → e≤8) ∧ (n%9=8 → e≤7) := by
  have h₁ : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 ∧ (4^j*n)%9=5 ∧
        (n%9=2 → j≤2) ∧ (n%9=8 → j≤1) := by
    rcases show n%9=2 ∨ n%9=5 ∨ n%9=8 by omega with a|a|a
    · exact ⟨2,by decide,by decide,by norm_num;omega,by omega,by omega⟩
    · exact ⟨3,by decide,by decide,by norm_num;omega,by omega,by omega⟩
    · exact ⟨1,by decide,by decide,by norm_num;omega,by omega,by omega⟩
  obtain ⟨j,hj,jb,he,h₂,h₈⟩ := h₁
  rcases show (4^j*n)%27=5 ∨ (4^j*n)%27=14 ∨ (4^j*n)%27=23 by omega with a|a|a
  · exact ⟨3+j,by omega,by omega,by rw [pow_add,mul_assoc];norm_num;omega,by omega,by omega⟩
  · exact ⟨6+j,by omega,by omega,by rw [pow_add,mul_assoc];norm_num;omega,by omega,by omega⟩
  · exact ⟨j,hj,by omega,a,by omega,by omega⟩

def Live (n : ℕ) := paired n ∧ n%3=2

lemma find_live {n : ℕ} (hn : 0 < n) (h : paired n) : ∃ x : ℕ, Live x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases digit h with a|a
    · have e : val n 1=n/4 := by
        have b := (four (n/4)).1
        rwa [show 4*(n/4)=n by omega] at b
      exact ih _ (show val n 1 < n by omega) (positive hn _) (suffix h _)
    · refine ⟨val n 1,suffix h _,?_⟩
      change T (T n)%3=2
      have o : T n%2=1 := by rw [T,ite_eq_right (by omega)];omega
      rw [T,ite_eq_right (by omega)]
      omega

/-- At a node the next inverse odd pair is immediately available. -/
def Node (u : ℕ) := paired u ∧ u%4=0 ∧ u%27=23

def child (u : ℕ) := (u-5)/9

lemma nextSlot {u : ℕ} (hu : Node u) :
    ∃ b e : ℕ, Node b ∧ b=4^e*child u ∧ 1 ≤ e ∧ e ≤ 9 ∧
      (child u%9=2 → e≤8) ∧ (child u%9=8 → e≤7) := by
  obtain ⟨p,d,a⟩ := hu
  let y := child u
  have h : 9*y+5=u ∧ y%4=3 ∧ y%3=2 := by unfold y child;omega
  have o : T y%2=1 := by rw [T,ite_eq_right (by omega)];omega
  have v : val y 1=u/4 := by
    change T (T y) = u/4
    rw [T,ite_eq_right (by omega),T,ite_eq_right (by omega)]
    omega
  have e : val u 1=u/4 := by
    have k := (four (u/4)).1
    rwa [show 4*(u/4)=u by omega] at k
  have py : paired y := prepend (by omega) (by rw [v,←e];exact suffix p 1)
  obtain ⟨j,hj,hb,ha,h₂,h₈⟩ := slot h.2.2
  refine ⟨4^j*y,j,⟨(fourPow py j).1,?_,ha⟩,rfl,hj,hb,h₂,h₈⟩
  obtain _|j := j
  · omega
  rw [pow_succ',mul_assoc]
  omega

lemma rootNode {n : ℕ} (hn : 0 < n) (h : paired n) : ∃ x : ℕ, Node x := by
  obtain ⟨x,hx⟩ := find_live hn h
  obtain ⟨j,hj,_,a,_⟩ := slot hx.2
  refine ⟨4^j*x,(fourPow hx.1 j).1,?_,a⟩
  obtain _|j := j
  · omega
  rw [pow_succ',mul_assoc]
  omega

def A (u : ℕ) := 4^9*u

lemma nodeA {u : ℕ} (h : Node u) : Node (A u) := by
  obtain ⟨a,b,c⟩ := h
  refine ⟨(fourPow a 9).1,?_,?_⟩ <;> unfold A <;> norm_num <;> omega

def B (u : ℕ) := if h : Node u then (nextSlot h).choose else 0

lemma nodeB {u : ℕ} (hu : Node u) :
    ∃ e : ℕ, Node (B u) ∧ B u=4^e*child u ∧ 1 ≤ e ∧ e ≤ 9 ∧
      (child u%9=2 → e≤8) ∧ (child u%9=8 → e≤7) := by
  unfold B
  rw [dite_eq_left hu]
  exact (nextSlot hu).choose_spec

lemma childFacts {u : ℕ} (h : Node u) : 9*child u+5=u ∧ child u%4=3 ∧ child u%3=2 := by
  obtain ⟨_,d,a⟩ := h
  unfold child
  omega

lemma exp_le {i j x y : ℕ} (h : y%4=3) (e : 4^i*x=4^j*y) : i ≤ j := by
  by_contra! a
  have k : 4^(j+1) ∣ 4^j*y := e ▸ (dvd_mul_of_dvd_left (pow_dvd_pow 4 a) x)
  rw [pow_succ] at k
  have b := Nat.dvd_of_mul_dvd_mul_left (by positivity) k
  omega

lemma binj {u v : ℕ} (hu : Node u) (hv : Node v) (eq : B u=B v) : u=v := by
  obtain ⟨i,_,e,_⟩ := nodeB hu
  obtain ⟨j,_,f,_⟩ := nodeB hv
  have a := childFacts hu
  have b := childFacts hv
  rw [e,f] at eq
  have r := Nat.le_antisymm (exp_le b.2.1 eq) (exp_le a.2.1 eq.symm)
  subst j
  have := Nat.eq_of_mul_eq_mul_left (by positivity) eq
  omega

lemma disjointAB {u v : ℕ} (hu : Node u) (hv : Node v) : A u ≠ B v := by
  intro e
  obtain ⟨i,_,f,_,le,_⟩ := nodeB hv
  have h : A u=4^10*(u/4) := by
    unfold A
    have := hu.2.1
    norm_num
    omega
  rw [h,f] at e
  have := exp_le (childFacts hv).2.1 e
  omega

/-- The factor two compensates for the worst slot. Modulo 81 the
two branches cannot behave worst simultaneously. -/
def height (u : ℕ) := if u%81=50 then 2*u else u

lemma bounds (u : ℕ) : u ≤ height u ∧ height u ≤ 2*u := by
  unfold height
  split <;> omega

lemma product {u : ℕ} (h : Node u) :
    9*height (A u)*height (B u) ≤ 2^35*height u^2 := by
  have a := childFacts h
  obtain ⟨i,_,e,_,le,h₂,h₈⟩ := nodeB h
  have up (k : ℕ) (hk : i ≤ k) : height (B u) ≤ 2*4^k*child u := by
    refine (bounds _).2.trans ?_
    rw [e,←mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk))
  rcases show child u%9=5 ∨ child u%9=2 ∨ child u%9=8 by omega with a₁|a₂|a₃
  · have x : height u=2*u := by unfold height;split <;>omega
    have y : height (A u)=4^9*u := by unfold height A; norm_num;omega
    have z := up 9 le
    rw [x,y]
    norm_num at z ⊢
    nlinarith [Nat.mul_le_mul_left u (show 9*height (B u) ≤ 524288*u by omega)]
  · have y : height (A u)=4^9*u := by unfold height A; norm_num;omega
    have z := up 8 (h₂ a₂)
    rw [y]
    norm_num at z ⊢
    nlinarith [Nat.mul_le_mul_left u (show 9*height (B u) ≤ 131072*u by omega),
      Nat.pow_le_pow_left (bounds u).1 2]
  · have y := (bounds (A u)).2
    unfold A at y ⊢
    have z := up 7 (h₈ a₃)
    norm_num at y z ⊢
    nlinarith [Nat.mul_le_mul y (show 9*height (B u) ≤ 32768*u by omega),
      Nat.pow_le_pow_left (bounds u).1 2]

def w (u : ℕ) := (height u:ℝ)^(-(1:ℝ)/16)

def c : ℝ := ((2:ℝ)^35/9)^(-(1:ℝ)/32)

lemma factor : 1/2 < c := by
  have h := Real.rpow_lt_rpow_of_neg (by positivity : (0:ℝ) < 2^35/9)
    (by norm_num : (2:ℝ)^35/9 < 2^32) (by norm_num : (-1:ℝ)/32 < 0)
  rw [←Real.rpow_natCast_mul (by norm_num),show ((32:ℕ):ℝ)*(-1/32)= -1 by norm_num,
    Real.rpow_neg_one,←one_div] at h
  exact h

lemma wpos {u : ℕ} (h : Node u) : 0 < w u := by
  have hu := h.2.2
  have z : 0 < height u := by have := bounds u;omega
  unfold w
  positivity

lemma mass {u : ℕ} (h : Node u) : 2*c*w u ≤ w (A u)+w (B u) := by
  have t : (9:ℝ)*height (A u)*height (B u) ≤ 2^35*(height u:ℝ)^2 := by
    exact_mod_cast product h
  have p : (0:ℝ)<height (A u) := by
    have := (nodeA h).2.2
    exact_mod_cast (show 0 < height (A u) by have := bounds (A u);omega)
  have q : (0:ℝ)<height (B u) := by
    obtain ⟨_,hh,_⟩ := nodeB h
    have := hh.2.2
    exact_mod_cast (show 0 < height (B u) by have := bounds (B u);omega)
  have a := Real.rpow_le_rpow_of_nonpos (mul_pos p q)
    (show (height (A u):ℝ)*height (B u) ≤ 2^35/9*(height u:ℝ)^2 by linarith only [t])
    (by norm_num : (-1:ℝ)/16 ≤ 0)
  have sqc : c^2 = ((2:ℝ)^35/9)^(-(1:ℝ)/16) := by
    unfold c
    rw [←Real.rpow_mul_natCast (by positivity)]
    norm_num
  have sqw : w u^2 = ((height u:ℝ)^2)^(-(1:ℝ)/16) := by
    unfold w
    rw [←Real.rpow_mul_natCast (by positivity),←Real.rpow_natCast_mul (by positivity),mul_comm]
  rw [Real.mul_rpow (by positivity) (by positivity),←sqc,←sqw,Real.mul_rpow p.le q.le] at a
  change c^2*w u^2 ≤ w (A u)*w (B u) at a
  have d := wpos (nodeA h)
  have b := wpos ((nodeB h).choose_spec.1)
  nlinarith only [a,d,b,sq_nonneg (w (A u)-w (B u))]

def nodes (X : ℕ) := (range (X+1)).filter (fun u => Node u ∧ height u ≤ X)

lemma nodes_mem {u X : ℕ} : u ∈ nodes X ↔ Node u ∧ height u ≤ X := by
  simp only [nodes,mem_filter,mem_range]
  exact ⟨fun h => h.2, fun h => ⟨by have := bounds u;omega,h⟩⟩

/-- No disjointness between layers of a tree is needed. We estimate
the weight flowing out of the finite set of all nodes of height ≤ X. -/
lemma outflow {u X : ℕ} (hu : u ∈ nodes X) (hp : 0<X) :
    (c-1/2)*w u ≤ ((nodes X).card:ℝ)*(X:ℝ)^(-(1:ℝ)/16) := by
  let s := nodes X
  let t := (s.image A) ∪ (s.image B)
  let d := (X:ℝ)^(-(1:ℝ)/16)
  have dp : 0 < d := by unfold d;positivity
  have live {i : ℕ} (hi : i ∈ s) : Node i := (nodes_mem.mp hi).1
  have live' {i : ℕ} (hi : i ∈ t) : Node i := by
    rcases mem_union.mp hi with a|b
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp a
      exact nodeA (live hj)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp b
      exact (nodeB (live hj)).choose_spec.1
  have injA : Set.InjOn A (s : Set ℕ) :=
    fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4^9) e
  have injB : Set.InjOn B (s : Set ℕ) :=
    fun _ hi _ hj e => binj (live hi) (live hj) e
  have dis : Disjoint (s.image A) (s.image B) := by
    apply disjoint_left.mpr
    intro i hi hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨k,hl,h⟩ := mem_image.mp hk
    exact disjointAB (live hj) (live hl) h.symm
  have lo : 2*c*∑ i ∈ s,w i ≤ ∑ i ∈ t,w i := by
    unfold t
    rw [sum_union dis,sum_image injA,sum_image injB,←sum_add_distrib,mul_sum]
    exact sum_le_sum fun _ h => mass (live h)
  have hi : ∑ i ∈ t,w i ≤ (∑ i ∈ s,w i)+((s.card:ℝ)+s.card)*d := by
    calc
      _ ≤ ∑ i ∈ t, ((if i ∈ s then w i else 0)+d) := by
        apply sum_le_sum
        intro i h
        split
        · exact le_add_of_nonneg_right dp.le
        · next a =>
          rw [zero_add]
          have g : X < height i := by
            by_contra! f
            exact a (nodes_mem.mpr ⟨live' h,f⟩)
          exact rpow_le_rpow_of_nonpos (by exact_mod_cast hp) (by exact_mod_cast g.le)
            (by norm_num)
      _ ≤ _ := by
        rw [sum_add_distrib,←sum_filter, sum_const,nsmul_eq_mul]
        refine add_le_add (sum_le_sum_of_subset_of_nonneg
          (fun i h => (mem_filter.mp h).2) (fun _ h _ => (wpos (live h)).le)) ?_
        unfold t
        rw [card_union_of_disjoint dis,card_image_iff.mpr injA,card_image_iff.mpr injB,Nat.cast_add]
  have a := single_le_sum (f:=w) (s:=s) (fun _ h => (wpos (live h)).le) hu
  have b := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr factor.le)
  change _ ≤ (s.card:ℝ)*d
  linarith only [lo,hi,b]

/-- Test only the first M pairs. -/
def pass (n M : ℕ) := ∀ i : ℕ, i < M → T^[2*i] n%2=T^[2*i+1] n%2

def candidates (X M : ℕ) := (range (X+1)).filter (fun n => 0<n ∧ pass n M)

lemma candidates_mem {n X M : ℕ} :
    n ∈ candidates X M ↔ n ≤ X ∧ 0 < n ∧ pass n M := by simp [candidates]

lemma power_rate (r : ℕ) :
    ((2:ℝ)^(16*r))^(-(1:ℝ)/16)=(2^r:ℝ)⁻¹ := by
  rw [←Real.rpow_natCast_mul (by norm_num),
    show ((16*r:ℕ):ℝ)*(-1/16)= -((r:ℕ):ℝ) by push_cast; ring,
    Real.rpow_neg (by norm_num),Real.rpow_natCast]

/-- A single positive survivor forces, for a fixed a, at least 2^k
positive survivors up to 2^(16(a+k)), uniformly in k. This applies
also to all finite-prefix tests, however long. -/
theorem amplification {n : ℕ} (hn : 0 < n) (h : paired n) :
    ∃ a : ℕ, ∀ k : ℕ, 2^k ≤ (nodes (2^(16*(a+k)))).card := by
  obtain ⟨u,hu⟩ := rootNode hn h
  let d := (c-1/2)*w u
  have dp : 0 < d := mul_pos (sub_pos.mpr factor) (wpos hu)
  obtain ⟨b,hb⟩ := exists_nat_gt (1/d)
  let a := b+height u
  have rate : 1 ≤ (2:ℝ)^a*d := by
    have p : (b:ℝ) ≤ 2^a := by
      exact_mod_cast (show b ≤ 2^a from (show b ≤ a by unfold a;omega).trans Nat.lt_two_pow_self.le)
    exact ((div_lt_iff₀ dp).mp (hb.trans_le p)).le
  refine ⟨a,fun k => ?_⟩
  have ub : height u ≤ 2^(16*(a+k)) :=
    (show height u ≤ 16*(a+k) by unfold a;omega).trans Nat.lt_two_pow_self.le
  have t := outflow (nodes_mem.mpr ⟨hu,ub⟩) (by positivity)
  rw [Nat.cast_pow,Nat.cast_ofNat,power_rate,←div_eq_mul_inv,le_div_iff₀ (by positivity),
      pow_add] at t
  have z : (2:ℝ)^k ≤ ((nodes (2^(16*(a+k)))).card:ℝ) := by
    refine le_trans ?_ t
    calc
      _ ≤ 2^k * (2^a*d) := le_mul_of_one_le_right (by positivity) rate
      _ = _ := by unfold d;ring
  exact_mod_cast z

/-- S0229 is equivalent to a cardinality saving in a sequence of
finite tests. No uniform upper bound on the first failure is assumed. -/
theorem finite_test :
    S.S0229 ↔ ∀ a : ℕ, ∃ k M : ℕ, (candidates (2^(16*(a+k))) M).card < 2^k := by
  constructor
  · intro h a
    let X := 2^(16*(a+0))
    have w (n : ℕ) : ∃ i : ℕ, 0 < n → T^[2*i] n%2 ≠ T^[2*i+1] n%2 := by
      by_cases hn : 0 < n
      · obtain ⟨i,hi⟩ := h n hn
        exact ⟨i,fun _ => hi⟩
      exact ⟨0,fun p => False.elim (hn p)⟩
    choose f hf using w
    let M := (∑ i ∈ range (X+1), f i)+1
    refine ⟨0,M,?_⟩
    have no : candidates X M=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨b,d,t⟩ := candidates_mem.mp hi
      have u : f i < M := Nat.lt_succ_of_le
        (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega)))
      exact hf i d (t _ u)
    change (candidates X M).card < 2^0
    simp [no]
  · intro h n hn
    by_contra! b
    obtain ⟨a,ha⟩ := amplification hn b
    obtain ⟨k,M,hk⟩ := h a
    refine hk.not_ge ((ha k).trans (card_le_card ?_))
    intro i hi
    obtain ⟨⟨p,_,e⟩,l⟩ := nodes_mem.mp hi
    exact candidates_mem.mpr ⟨(bounds i).1.trans l,by omega,fun j _ => p j⟩

namespace Sparse
/-! A two-sided estimate on the whole set, not just a single trajectory.
The cost records each odd letter and each complete block of nine
consecutive even letters in the individual runs (without overlap).
Given a terminal value, a short final run is determined modulo 9
by looking at the terminal value modulo 27. -/

lemma truncate {n k l : ℕ} (h : pass n k) (e : l ≤ k) : pass n l :=
  fun i hi => h i (hi.trans_le e)

lemma later {n k j l : ℕ} (h : pass n k) (e : j+l ≤ k) : pass (val n j) l := by
  intro i hi
  have a := h (j+i) (by omega)
  rw [mul_add,add_comm (2*j),Function.iterate_succ_apply',Function.iterate_add_apply] at a
  rw [Function.iterate_succ_apply']
  exact a

lemma pairDigit {n i k : ℕ} (h : pass n k) (hi : i<k) :
    val n i%4=0 ∨ val n i%4=3 := by
  have a := h i hi
  rw [Function.iterate_succ_apply'] at a
  change val n i%2=T (val n i)%2 at a
  rw [T] at a
  split at a <;>omega

lemma doubleCount {n k : ℕ} (h : pass n k) : oddCount T n (2*k) = 2*num n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,show 2*k+2=2*k+1+1 by omega,oddCount,oddCount,
      ih (truncate h (by omega)),num]
    unfold val
    rw [← h k (by omega)]
    omega

lemma pairAgree {x y k : ℕ} (hx : pass x k) (hy : pass y k)
    (eq : ∀ i, i < k → val x i%2 = val y i%2) : x%4^k=y%4^k := by
  rw [show (4:ℕ)=2^2 by decide,←pow_mul]
  apply (Loop.T002_part1 ..).mp
  intro i hi
  have e := eq (i/2) (by omega)
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [show i=2*(i/2) by omega];exact e
  · rw [show i=2*(i/2)+1 by omega,← hx _ (by omega),← hy _ (by omega)]
    exact e

def Active (n k : ℕ) := pass n k ∧ n%3=2

lemma shorten {n k l : ℕ} (h : Active n k) (e : l≤k) : Active n l :=
  ⟨truncate h.1 e,h.2⟩

def zeros (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if val n k%2=0 then zeros n k+1 else 0

def past (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => if val n k%2=0 then past n k else past n k + zeros n k/9

def blocks (n k : ℕ) := past n k+zeros n k/9
def V := (13928:ℝ)/10000
def W := (28656:ℝ)/10000
def M := (2865:ℝ)/1000
def R := (16955:ℝ)/10000
def U := V^3
def cost (n k : ℕ) := R^num n k * 18^blocks n k
def prob (n k : ℕ) := W^num n k / cost n k^2

lemma cp (n k : ℕ) : 0 < cost n k := by unfold cost R;positivity

lemma pp (n k : ℕ) : 0 < prob n k := by
  have := cp n k
  unfold prob W
  positivity

lemma num_le (n k : ℕ) : num n k ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [num];omega

lemma zl (n k : ℕ) : zeros n k ≤ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [zeros];split <;>omega

lemma tail {n k i : ℕ} (hi : i < k) (h : k ≤ i+zeros n k) : val n i%2=0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [zeros] at h
    split at h
    · next e =>
      by_cases t : i=k
      · rwa [t]
      exact ih (by omega) (by omega)
    · omega

lemma last {n k : ℕ} (h : zeros n k < k) : val n (k-zeros n k-1)%2=1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [zeros] at h ⊢
    split
    · next a =>
      rw [ite_eq_left a] at h
      rw [show k+1-(zeros n k+1)-1=k-zeros n k-1 by omega]
      exact ih (by omega)
    · next a =>
      rw [show k+1-0-1=k by omega]
      omega

lemma eStep {n i : ℕ} (h : pass n (i+1)) (e : val n i%2=0) : 4*val n (i+1)=val n i := by
  have d := pairDigit h (by omega : i < i+1)
  rw [shift]
  change 4*T (T (val n i)) = val n i
  have t : T (val n i)%2=0 := by rw [T,ite_eq_left e];omega
  rw [T,ite_eq_left t,T,ite_eq_left e]
  omega

lemma oStep {n i : ℕ} (h : pass n (i+1)) (e : val n i%2=1) : 4*val n (i+1)=9*val n i+5 := by
  have d := pairDigit h (by omega : i < i+1)
  rw [shift]
  change 4*T (T (val n i)) = 9*val n i+5
  have t : T (val n i)%2=1 := by rw [T,ite_eq_right (by omega)];omega
  rw [T,ite_eq_right (by omega),T,ite_eq_right (by omega)]
  omega

lemma even_run {n j d : ℕ} (h : pass n (j+d)) (e : d ≤ zeros n (j+d)) :
    4^d*val n (j+d)=val n j ∧ num n (j+d)=num n j ∧
    zeros n (j+d)=zeros n j+d ∧ past n (j+d)=past n j := by
  induction d with
  | zero => simp
  | succ d ih =>
    change d+1 ≤ zeros n (j+d+1) at e
    have p := tail (n:=n) (k:=j+d+1) (i:=j+d) (by omega) (by omega)
    rw [zeros,ite_eq_left p] at e
    obtain ⟨a,b,c,t⟩ := ih (truncate h (by omega)) (by omega)
    rw [←Nat.add_assoc j d 1,pow_succ,mul_assoc,eStep (i:=j+d) h p,num,zeros,past,ite_eq_left p,ite_eq_left p,
        p,a,b,c,t]
    simp [add_assoc]

lemma long_run {n k : ℕ} (h : pass n k) (e : 9 ≤ zeros n k) :
    9 ≤ k ∧ 4^9*val n k=val n (k-9) ∧ num n k=num n (k-9) ∧
      cost n k=18*cost n (k-9) := by
  have le := zl n k
  have eq : k-9+9=k := by omega
  have p := even_run (j:=k-9) (d:=9) (n:=n) (by rwa [eq]) (by rwa [eq])
  rw [eq] at p
  obtain ⟨a,b,c,t⟩ := p
  have g : blocks n k=blocks n (k-9)+1 := by unfold blocks;omega
  refine ⟨by omega,a,b,?_⟩
  unfold cost
  rw [g,b,pow_succ]
  ring

lemma odd_cost {n k : ℕ} (h : val n k%2=1) : cost n (k+1)=R*cost n k := by
  have b : blocks n (k+1)=blocks n k := by simp [blocks,past,zeros,h]
  unfold cost
  rw [b,num,h,pow_succ]
  ring

lemma even_cost {n k : ℕ} (h : pass n (k+1)) (e : val n k%2=0) :
    cost n (k+1) ≤ cost n k +
      if 9 ≤ zeros n (k+1) then 18*cost n (k+1-9) else 0 := by
  split
  · next a =>
    rw [(long_run h a).2.2.2]
    exact le_add_of_nonneg_left (cp ..).le
  · next a =>
    have b : blocks n (k+1)=blocks n k := by
      unfold blocks
      rw [zeros,ite_eq_left e] at a
      rw [past,zeros,ite_eq_left e,ite_eq_left e]
      omega
    simp [cost,b,num,e]

def Sep (s : Finset ℕ) (k : ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, (∀ i, i < k → val x i%2=val y i%2) → x=y

lemma forget {s : Finset ℕ} {k j : ℕ} (a : Sep s k) {t : Finset ℕ} (b : t ⊆ s)
    (c : ∀ x ∈ t, ∀ y ∈ t, ∀ i, j ≤ i → i < k → val x i%2=val y i%2) : Sep t j := by
  intro x hx y hy eq
  apply a _ (b hx) _ (b hy)
  intro i hi
  exact if h : i < j then eq i h else c _ hx _ hy _ (by omega) hi

/-- Exponential moment of the forward word. A long run costs at
most the corresponding moment nine levels earlier times 18. -/
lemma forward (k : ℕ) (s : Finset ℕ) (ps : ∀ x ∈ s, pass x k) (hs : Sep s k) :
    ∑ x ∈ s, cost x k ≤ U^k := by
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    cases k with
    | zero =>
      have t : s.card ≤ 1 := card_le_one.mpr (fun x hx y hy => hs _ hx _ hy (by intros;omega))
      simpa [cost,num,blocks,past,zeros] using (show (s.card:ℝ) ≤ 1 by exact_mod_cast t)
    | succ k =>
      let t := s.filter (fun x => val x k%2=0)
      let v := s.filter (fun x => val x k%2≠0)
      let z := t.filter (fun x => 9 ≤ zeros x (k+1))
      have ts : t ⊆ s := filter_subset ..
      have vs : v ⊆ s := filter_subset ..
      have zs : z ⊆ s := (filter_subset ..).trans ts
      have a : ∑ x ∈ t,cost x k ≤ U^k := by
        apply ih k (by omega) _ (fun _ h => truncate (ps _ (ts h)) (by omega))
        refine forget hs ts ?_
        intro x hx y hy i hi hj
        rw [show i=k by omega,(mem_filter.mp hx).2,(mem_filter.mp hy).2]
      have b : ∑ x ∈ v,cost x k ≤ U^k := by
        apply ih k (by omega) _ (fun _ h => truncate (ps _ (vs h)) (by omega))
        refine forget hs vs ?_
        intro x hx y hy i hi hj
        have p := (mem_filter.mp hx).2
        have q := (mem_filter.mp hy).2
        rw [show i=k by omega]
        omega
      have d : ∑ x ∈ z,cost x (k+1-9) ≤ (U-1-R)/18*U^k := by
        by_cases l : 8 ≤ k
        · refine (ih (k+1-9) (by omega) z (fun _ h => truncate (ps _ (zs h)) (by omega)) (forget hs zs ?_)).trans ?_
          · intro x hx y hy i hi hj
            have p := (mem_filter.mp hx).2
            have q := (mem_filter.mp hy).2
            rw [tail hj (by omega : k+1 ≤ i+zeros x (k+1)),
              tail hj (by omega : k+1 ≤ i+zeros y (k+1))]
          · have g : (1:ℝ) ≤ (U-1-R)/18*U^8 := by norm_num [R,U,V]
            have o : 0<U := by norm_num [U,V]
            have e : U^k=U^8*U^(k+1-9) := by rw [←pow_add,show 8+(k+1-9)=k by omega]
            rw [e,←mul_assoc]
            exact le_mul_of_one_le_left (by positivity) g
        · have e : z=∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro x hx
            have := (mem_filter.mp hx).2
            have := zl x (k+1)
            omega
          rw [e,sum_empty]
          exact mul_nonneg (by norm_num [R,U,V]) (by unfold U V;positivity)
      have g := sum_le_sum (s:=t) (f:=fun x => cost x (k+1))
        (fun x h => even_cost (ps _ (ts h)) (mem_filter.mp h).2)
      rw [sum_add_distrib,←sum_filter,←mul_sum] at g
      change _ ≤ _+18*∑ x ∈ z,cost x (k+1-9) at g
      have f : ∑ x ∈ v, cost x (k+1) = R*∑ x ∈ v, cost x k := by
        rw [mul_sum]
        exact sum_congr rfl (fun x h => odd_cost (by have := (mem_filter.mp h).2;omega))
      have r : 0 < R := by norm_num [R]
      have q : (∑ x ∈ t,cost x (k+1)) + ∑ x ∈ v,cost x (k+1) = ∑ x ∈ s,cost x (k+1) :=
        sum_filter_add_sum_filter_not ..
      rw [←q,f,pow_succ]
      linarith only [a,mul_le_mul_of_nonneg_left b r.le,d,g]

lemma live_mod {n k : ℕ} (h : Active n k) : val n k%3=2 := by
  induction k with
  | zero => exact h.2
  | succ k ih =>
    have p := ih (shorten h (by omega))
    rcases Nat.mod_two_eq_zero_or_one (val n k) with a|a
    · have := eStep h.1 a
      omega
    · have := oStep h.1 a
      omega

/-- The order of 4 modulo 27 is nine. -/
lemma order9 (d : ℕ) (h : 4^d*23%27=23) : d%9=0 := by
  have a (j : ℕ) : (4^j*23)%9=(23+6*j)%9 := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ',mul_assoc];omega
  have b (j : ℕ) : (64^j*23)%27=(23+18*j)%27 := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ',mul_assoc];omega
  have e : d=3*(d/3) := by have := a d;omega
  conv_lhs at h => rw [e,pow_mul]
  have t := b (d/3)
  change 64^(d/3)*23%27=23 at h
  omega

lemma unique {y d e : ℕ} (hd : d<9) (he : e<9)
    (p : 4^(d+1)*y%27=23) (q : 4^(e+1)*y%27=23) : d=e := by
  wlog l : e ≤ d generalizing e d
  · exact (this he hd q p (by omega)).symm
  have t : 4^(d-e)*23%27=23 := by
    rw [show d+1=d-e+(e+1) by omega,pow_add,mul_assoc,Nat.mul_mod,q] at p
    rw [Nat.mul_mod]
    exact p
  have := order9 _ t
  omega

def prev (n k : ℕ) := k-zeros n k-1

lemma short_run {n k : ℕ} (h : Active n k) (e : zeros n k < 9) (a : zeros n k < k) :
    4^(zeros n k+1)*val n k=9*val n (prev n k)+5 ∧
    4^(zeros n k+1)*val n k%27=23 ∧
    prob n k=W/R^2*prob n (prev n k) := by
  let j := prev n k
  have b : j+1+zeros n k=k := by unfold j prev;omega
  have t := even_run (j:=j+1) (d:=zeros n k) (n:=n) (by rw [b];exact h.1) (by rw [b])
  rw [b] at t
  obtain ⟨m,l,_,f⟩ := t
  have o : val n j%2=1 := last a
  have z : 4^(zeros n k+1)*val n k=9*val n j+5 := by
    rw [pow_succ',mul_assoc,m,oStep (truncate h.1 (by omega)) o]
  have r := live_mod (shorten h (by omega : j≤k))
  refine ⟨z,by omega,?_⟩
  have x : blocks n k=blocks n j := by
    unfold blocks
    rw [f,past,ite_eq_right (by omega),Nat.div_eq_of_lt e,add_zero]
  rw [num,o] at l
  change _ = _*prob n j
  unfold prob cost
  rw [l,x,pow_succ,pow_succ]
  ring

lemma long_prob {n k : ℕ} (h : Active n k) (a : 9 ≤ zeros n k) :
    prob n k=1/18^2*prob n (k-9) := by
  have t := long_run h.1 a
  unfold prob
  rw [t.2.2.1,t.2.2.2]
  ring

/-- Backwards, each terminal value has at most one short option
and one option to remove nine even letters. -/
lemma backward (k : ℕ) (s : Finset ℕ) (y : ℕ)
    (ps : ∀ x ∈ s, Active x k) (hs : ∀ x ∈ s, val x k=y) :
    ∑ x ∈ s, prob x k ≤ 400 := by
  induction k using Nat.strong_induction_on generalizing s y with
  | ind k ih =>
    let P (x : ℕ) := zeros x k < 9 ∧ zeros x k < k
    let t := s.filter P
    let v := s.filter (fun x => ¬P x)
    have ts : t ⊆ s := filter_subset ..
    have vs : v ⊆ s := filter_subset ..
    have a : ∑ x ∈ t, prob x k ≤ W/R^2*400 := by
      rcases t.eq_empty_or_nonempty with g|⟨x,hx⟩
      · rw [g,sum_empty]
        norm_num [R,W]
      have p (i) (hi : i ∈ t) : P i := (mem_filter.mp hi).2
      have q (i) (hi : i ∈ t) :
          4^(zeros i k+1)*y=9*val i (prev i k)+5 ∧
          4^(zeros i k+1)*y%27=23 ∧ prob i k=W/R^2*prob i (prev i k) := by
        rw [←hs _ (ts hi)]
        exact short_run (ps _ (ts hi)) (p _ hi).1 (p _ hi).2
      have eq (i) (hi : i ∈ t) : zeros i k = zeros x k :=
        unique (p _ hi).1 (p _ hx).1 (q _ hi).2.1 (q _ hx).2.1
      have eq' (i) (hi : i ∈ t) : prev i k = prev x k := by unfold prev;rw [eq i hi]
      have f (i) (hi : i ∈ t) : val i (prev x k)=val x (prev x k) := by
        have h := (q _ hi).1
        rw [eq i hi,eq' i hi,(q _ hx).1] at h
        omega
      have lt : prev x k < k := by unfold prev;have := (p x hx).2;omega
      have d := ih (prev x k) lt t _ (fun _ h => shorten (ps _ (ts h)) lt.le) f
      refine le_trans ?_ (mul_le_mul_of_nonneg_left d (by norm_num [R,W] : 0 ≤ W/R^2))
      rw [mul_sum]
      exact le_of_eq (sum_congr rfl (fun i hi => by rw [(q i hi).2.2,eq' i hi]))
    have b : ∑ x ∈ v,prob x k ≤ 1/18^2*400 := by
      by_cases p : 9 ≤ k
      · have e (i) (hi : i ∈ v) : 9 ≤ zeros i k := by
          have h : ¬P i := (mem_filter.mp hi).2
          unfold P at h
          omega
        have f (i) (hi : i ∈ v) : val i (k-9)=4^9*y := by
          rw [←hs _ (vs hi)]
          exact (long_run (ps _ (vs hi)).1 (e _ hi)).2.1.symm
        have d := ih (k-9) (by omega) v _ (fun _ h => shorten (ps _ (vs h)) (by omega)) f
        refine le_trans ?_ (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 1/18^2))
        rw [mul_sum]
        exact le_of_eq (sum_congr rfl (fun i hi => long_prob (ps _ (vs hi)) (e i hi)))
      · have e (i) (hi : i ∈ v) : i=4^k*y ∧ prob i k=1 := by
          have h : ¬P i := (mem_filter.mp hi).2
          unfold P at h
          have l := zl i k
          have u := even_run (j:=0) (d:=k) (n:=i) (by rw [zero_add]; exact (ps _ (vs hi)).1) (by rw [zero_add];omega)
          rw [zero_add] at u
          refine ⟨by rw [←hs _ (vs hi),u.1];rfl,?_⟩
          have t : blocks i k=0 := by rw [blocks,u.2.2.2,past,Nat.div_eq_of_lt (by omega)]
          simp [prob,cost,t,u.2.1,num]
        have z : v.card ≤ 1 := card_le_one.mpr (fun i hi j hj =>
          (e _ hi).1.trans (e _ hj).1.symm)
        rw [sum_congr rfl (show ∀ i ∈ v, prob i k=(1:ℝ) from fun i hi => (e i hi).2),
          sum_const,nsmul_eq_mul,mul_one]
        exact (show (v.card:ℝ) ≤ 1 by exact_mod_cast z).trans (by norm_num)
    have u : (∑ x ∈ t,prob x k)+∑ x ∈ v,prob x k=∑ x ∈ s,prob x k :=
      sum_filter_add_sum_filter_not ..
    rw [←u]
    exact (add_le_add a b).trans (by norm_num [R,W])

lemma vp : 1 < V := by norm_num [V]
lemma wp : 0 < W := by norm_num [W]
lemma mp : 0 < M := by norm_num [M]
lemma rp : 0 < R := by norm_num [R]

def level (a : ℕ) := 27*a/17+2

lemma high (a : ℕ) : 2*9^a < 4^level a := by
  have p : (2*9^a)^17 < (4^level a : ℕ)^17 := by
    rw [mul_pow,←pow_mul,←pow_mul,mul_comm a,pow_mul]
    calc
      _ ≤ 2^17*(4^27)^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
      _ < 4^17*(4^27)^a := Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ ≤ _ := by
        rw [←pow_mul,←pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold level;omega)
  exact lt_of_not_ge (fun b => p.not_ge (Nat.pow_le_pow_left b 17))

lemma scale (a : ℕ) : V^(2*level a) ≤ 4*M^a := by
  have mv := vp
  have m := mp
  have t : (V^(2*level a))^17 ≤ (4*M^a)^17 := by
    rw [←pow_mul,mul_pow,←pow_mul,mul_comm a,pow_mul M]
    calc
      _ ≤ V^(4*17+54*a) := pow_le_pow_right₀ mv.le (by unfold level;omega)
      _ ≤ _ := by
        rw [pow_add,pow_mul,pow_mul V 54]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by norm_num [V]) _)
          (pow_le_pow_left₀ (by positivity) (by norm_num [V,M]) _) (by positivity) (by positivity)
  exact le_of_not_gt (fun u => t.not_gt (pow_lt_pow_left₀ u (by positivity) (by decide)))

lemma terminal {x k : ℕ} (h : pass x k) (p : x < 4^k) :
    val x k < 4^level (num x k) := by
  refine lt_trans ?_ (high _)
  have a : 3^oddCount T x (2*k) = 9^num x k := by rw [doubleCount h,pow_mul];norm_num
  have b : 2^(2*k) = 4^k := by rw [pow_mul];norm_num
  have t := S0223Aux.Critical.err x (2*k)
  rw [a,b] at t
  unfold val
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(2*k))
  rw [Loop.T003_affine,a,b]
  exact (Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left p
    (by positivity : 0 < 9^num x k)) t).trans_eq (by ring)

/-- The slack in the rational constants also controls the number
of remaining pairs required when induction is applied again. -/
lemma shrink {x k : ℕ} (p : 4000*cost x k < V^k) :
    level (num x k) < k ∧ k+512*level (num x k) ≤ 512*k := by
  let a := num x k
  let d : ℝ := 1+3/1000
  have v := vp
  have g : 0<V := by linarith
  have r := rp
  have w := mp
  have dp : 1 ≤ d := by norm_num [d]
  have t : V^2 ≤ d^320 :=
    (show V^2 ≤ 1+((320:ℕ):ℝ)*(3/1000) by norm_num [V]).trans
      (one_add_mul_le_pow (by norm_num : -(2:ℝ) ≤ 3/1000) 320)
  have h : (V^2)^(a/320) ≤ d^a :=
    (pow_le_pow_left₀ (sq_nonneg V) t _).trans (by
      rw [←pow_mul]
      exact pow_le_pow_right₀ dp (by omega))
  have u : (M*d)^a ≤ cost x k^2 := by
    unfold cost
    rw [mul_pow (R^num x k),←pow_mul R,mul_comm (num x k),pow_mul R]
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ M*d)
      (by norm_num [M,R,d] : M*d ≤ R^2) _).trans
        (le_mul_of_one_le_right (by positivity)
          (one_le_pow₀ (one_le_pow₀ (by norm_num))))
  have j : V^(2*(level a+a/320)) ≤ 4*cost x k^2 := by
    rw [mul_add,pow_add,pow_mul V 2 (a/320)]
    refine (mul_le_mul (scale a) h (by positivity) (by positivity)).trans ?_
    rw [mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_left u (by norm_num)
  have z : (V^(level a+a/320))^2 < (V^k)^2 := by
    rw [←pow_mul,mul_comm (level a+a/320)]
    have b := cp x k
    nlinarith [pow_lt_pow_left₀ p (by positivity) (show (2:ℕ) ≠ 0 by decide)]
  have m : level a+a/320 < k := lt_of_not_ge fun t => z.not_ge
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ v.le t) 2)
  change level a < k ∧ k+512*level a ≤ 512*k
  unfold level at *
  omega

def Small (k : ℕ) := ∀ s : Finset ℕ,
    (∀ x ∈ s, Active x (512*k)) → (∀ x ∈ s, x < 4^k) → (s.card:ℝ) ≤ 8000*V^(2*k)

lemma layer {k : ℕ} (ih : ∀ l, l < k → Small l) (a : ℕ) (s : Finset ℕ)
    (hs : ∀ x ∈ s, Active x (512*k)) (bs : ∀ x ∈ s, x < 4^k)
    (p : ∀ x ∈ s, 4000*cost x k < V^k) (q : ∀ x ∈ s, num x k=a) :
    ∑ x ∈ s, (1:ℝ)/cost x k^2 ≤ 12800000*(M/W)^a := by
  have pos := mp
  have w := wp
  rcases s.eq_empty_or_nonempty with e|⟨x,hx⟩
  · rw [e,sum_empty];positivity
  let f (i : ℕ) := val i k
  let t := s.image f
  have lt : level a < k ∧ k+512*level a ≤ 512*k := by rw [←q x hx];exact shrink (p _ hx)
  have c : (t.card:ℝ) ≤ 8000*V^(2*level a) := by
    apply ih _ lt.1
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact ⟨later (hs _ hi).1 lt.2,live_mod (shorten (hs _ hi) (by omega))⟩
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      rw [← q i hi]
      exact terminal (truncate (hs _ hi).1 (by omega)) (bs _ hi)
  have u : ∑ x ∈ s, prob x k ≤ (t.card:ℝ)*400 := by
    have e (i : ℕ) (hi : i ∈ s) : f i ∈ t := mem_image_of_mem f hi
    rw [←sum_fiberwise_of_maps_to e]
    refine le_trans (sum_le_sum (g:=fun _ => (400:ℝ)) ?_) (by simp)
    intro y _
    exact backward k _ y (fun _ h => shorten (hs _ (mem_filter.mp h).1) (by omega)) (fun _ h => (mem_filter.mp h).2)
  rw [div_pow,←mul_div_assoc,le_div_iff₀ (by positivity),sum_mul]
  refine le_trans ?_ (u.trans ?_)
  · exact le_of_eq (sum_congr rfl (fun i hi => by unfold prob;rw [q _ hi];ring))
  · linarith only [c,scale a]

lemma rat_sum (k : ℕ) : ∑ a ∈ range (k+1),(M/W)^a ≤ 5000 := by
  have h : M/W < 1 := by norm_num [M,W]
  have p : 0 < M/W := div_pos mp wp
  have a := geom_sum_mul (M/W) (k+1)
  have b : 1 ≤ 5000*(1-M/W) := by norm_num [M,W]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h)
  linarith only [a,b,show 0 < (M/W)^(k+1) by positivity]

lemma bill {k : ℕ} (ih : ∀ l, l < k → Small l) (s : Finset ℕ)
    (hs : ∀ x ∈ s, Active x (512*k)) (bs : ∀ x ∈ s, x < 4^k)
    (p : ∀ x ∈ s, 4000*cost x k < V^k) :
    ∑ x ∈ s, (1:ℝ)/cost x k^2 ≤ 64000000000 := by
  have e (i : ℕ) (_ : i ∈ s) : (fun x => num x k) i ∈ range (k+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (num_le i k))
  rw [←sum_fiberwise_of_maps_to e]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (rat_sum k)
    (show (0:ℝ) ≤ 12800000 by norm_num)).trans (by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  exact layer ih a _ (fun _ h => hs _ (mem_filter.mp h).1)
    (fun _ h => bs _ (mem_filter.mp h).1) (fun _ h => p _ (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2)

/-- Use the two budgets simultaneously. Cheap words land at a
strictly lower level, allowing induction for the possible endpoints. -/
theorem live_upper (k : ℕ) : Small k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro s hs bs
    have a : Sep s k := by
      intro x hx y hy eq
      have t := pairAgree (truncate (hs _ hx).1 (by omega : k ≤ 512*k))
        (truncate (hs _ hy).1 (by omega)) eq
      rwa [Nat.mod_eq_of_lt (bs _ hx),Nat.mod_eq_of_lt (bs _ hy)] at t
    have f := forward k s (fun _ h => truncate (hs _ h).1 (by omega)) a
    let P (x : ℕ) := 4000*cost x k < V^k
    let t := s.filter P
    let v := s.filter (fun x => ¬P x)
    have b := bill ih t (fun _ h => hs _ (mem_filter.mp h).1)
      (fun _ h => bs _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
    have mv := vp
    have m : 0 < V := by linarith
    have ti : (t.card:ℝ) ≤ 4000*V^(2*k) := by
      have e (i) (hi : i ∈ t) : (1:ℝ) ≤ V^(2*k)/16000000 * (1/cost i k^2) := by
        have u : 4000*cost i k < V^k := (mem_filter.mp hi).2
        have d := cp i k
        rw [mul_one_div,le_div_iff₀ (by positivity),mul_comm 2 k,pow_mul]
        nlinarith [pow_lt_pow_left₀ u (by positivity) (show (2:ℕ) ≠ 0 by decide)]
      have z := sum_le_sum e
      rw [sum_const,nsmul_eq_mul,mul_one,←mul_sum] at z
      exact z.trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq (by ring))
    have vi : (v.card:ℝ) ≤ 4000*V^(2*k) := by
      have e (i) (hi : i ∈ v) : V^k ≤ 4000*cost i k := not_lt.mp (mem_filter.mp hi).2
      have z := sum_le_sum e
      rw [sum_const,nsmul_eq_mul,←mul_sum] at z
      have b : ∑ i ∈ v,cost i k ≤ U^k := (sum_le_sum_of_subset_of_nonneg
        (filter_subset ..) (fun _ _ _ => (cp ..).le)).trans f
      apply le_of_mul_le_mul_right _ (pow_pos m k)
      refine z.trans ((mul_le_mul_of_nonneg_left b (by norm_num)).trans_eq ?_)
      rw [mul_assoc,←pow_add,U,←pow_mul,show 2*k+k=3*k by omega]
    have c : (t.card:ℝ)+v.card=s.card := by
      exact_mod_cast (show t.card+v.card=s.card from card_filter_add_card_filter_not ..)
    linarith only [ti,vi,c]

/-- Even initial pairs reduce the radius. The first odd pair
lands in residue 2 mod 3 and increases the radius by at most four.
This is an estimate for a finite test, without assuming a single
infinite survivor exists. -/
theorem finite_upper (k : ℕ) (s : Finset ℕ) (ps : ∀ x ∈ s, pass x (512*(k+1)+1))
    (bs : ∀ x ∈ s, x < 4^k) :
    (s.card:ℝ) ≤ 35000*(193989184/100000000:ℝ)^k := by
  rw [show (193989184/100000000:ℝ) = V^2 by norm_num [V],←pow_mul]
  induction k generalizing s with
  | zero =>
    have a : s.card ≤ 1 := card_le_one.mpr (fun i hi j hj => by
      have := bs i hi
      have := bs j hj
      norm_num at *
      omega)
    exact (show (s.card:ℝ) ≤ 1 by exact_mod_cast a).trans (by norm_num)
  | succ k ih =>
    let f (i : ℕ) := val i 1
    let t := s.filter (fun i => i%2=0)
    let v := s.filter (fun i => ¬i%2=0)
    have te (i) (hi : i ∈ t) : 4*f i=i := eStep
      (truncate (ps _ (mem_filter.mp hi).1) (by omega : 0+1 ≤ _)) (mem_filter.mp hi).2
    have ve (i) (hi : i ∈ v) : 4*f i=9*i+5 := oStep
      (truncate (ps _ (mem_filter.mp hi).1) (by omega : 0+1 ≤ _))
      (show i%2=1 by have := (mem_filter.mp hi).2;omega)
    have ti : (t.card:ℝ) ≤ 35000*V^(2*k) := by
      have h : Set.InjOn f (t : Set ℕ) := by
        intro i hi j hj e
        have := te i hi
        have := te j hj
        change f i=f j at e
        omega
      rw [←card_image_iff.mpr h]
      apply ih
      · intro y hy
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
        exact later (ps _ (mem_filter.mp hi).1) (by omega)
      · intro y hy
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
        have a := bs i (mem_filter.mp hi).1
        rw [pow_succ] at a
        have := te i hi
        omega
    have vi : (v.card:ℝ) ≤ 8000*V^(2*(k+2)) := by
      have h : Set.InjOn f (v : Set ℕ) := by
        intro i hi j hj e
        have := ve i hi
        have := ve j hj
        change f i=f j at e
        omega
      rw [←card_image_iff.mpr h]
      apply live_upper
      · intro y hy
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
        exact ⟨later (ps _ (mem_filter.mp hi).1) (by omega),by have := ve i hi;omega⟩
      · intro y hy
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
        have a := bs i (mem_filter.mp hi).1
        rw [show k+2=k+1+1 by omega,pow_succ _ (k+1)]
        have := ve i hi
        omega
    have c : (t.card:ℝ)+v.card=s.card := by
      exact_mod_cast (show t.card+v.card=s.card from card_filter_add_card_filter_not ..)
    rw [←c]
    refine (add_le_add ti vi).trans ?_
    rw [mul_add 2 k 2,mul_add 2 k 1,pow_add,pow_add V (2*k) (2*1)]
    have a : 35000+8000*V^(2*2) ≤ 35000*V^(2*1) := by norm_num [V]
    have b : 0 < V := by norm_num [V]
    linarith only [mul_le_mul_of_nonneg_right a (pow_pos b (2*k)).le]

end Sparse

/-! ## The sparse verification criterion -/

def sieve (t : ℕ) : Finset ℕ :=
  (range (4^(8*t))).filter (fun n =>
    n%4=0 ∧ n%27=23 ∧ ∀ i : Fin (512*(8*t+1)+1),
      T^[2*i.val] n%2 = T^[2*i.val+1] n%2)

def unverified (t m : ℕ) : Finset ℕ :=
  (sieve t).filter (fun n => ∀ j : Fin m, T^[j.val] n ≠ 1)

theorem sieve_bound (t : ℕ) :
    ((sieve t).card:ℝ) ≤ 35000*(193989184/100000000:ℝ)^(8*t) := by
  apply Sparse.finite_upper
  · intro x hx i hi
    exact (mem_filter.mp hx).2.2.2 ⟨i,hi⟩
  · exact fun _ h => mem_range.mp (mem_filter.mp h).1

lemma in_sieve {t n : ℕ} (h : n ∈ nodes (2^(16*t))) : n ∈ sieve t := by
  obtain ⟨⟨p,d,a⟩,b⟩ := nodes_mem.mp h
  have up := (bounds n).1.trans b
  have unit : 4^(8*t)%3=1 := by rw [Nat.pow_mod];simp
  rw [show (2:ℕ)^(16*t)=4^(8*t) by
    rw [show 16*t=2*(8*t) by ring,pow_mul];norm_num] at up
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),d,a,fun i => p i.val⟩

/-- The same nodes obstruct verification to *every* finite time. -/
theorem obstruction (h : ¬ S.S0229) :
    ∃ a : ℕ, ∀ k m : ℕ, 2^k ≤ (unverified (a+k) m).card := by
  unfold S.S0229 at h
  push Not at h
  obtain ⟨n,hn,p⟩ := h
  obtain ⟨a,ha⟩ := amplification hn p
  refine ⟨a,fun k m => (ha k).trans (card_le_card ?_)⟩
  intro x hx
  refine mem_filter.mpr ⟨in_sieve hx,?_⟩
  intro j hj
  exact never_one (nodes_mem.mp hx).1.1 ⟨j.val,hj⟩

/-- For each offset, it suffices to verify all but fewer than 2^k
starts of one finite sieve up to one finite time. The time and k
are allowed to depend on the offset. -/
theorem sparse_suffices
    (h : ∀ a : ℕ, ∃ k m : ℕ, (unverified (a+k) m).card < 2^k) : S.S0229 := by
  by_contra bad
  obtain ⟨a,ha⟩ := obstruction bad
  obtain ⟨k,m,c⟩ := h a
  exact c.not_ge (ha k m)

lemma verify (goal : S.Goal) (t : ℕ) : ∃ m, unverified t m=∅ := by
  have h (x : ℕ) : ∃ j : ℕ, 0 < x → T^[j] x=1 := by
    by_cases p : 0 < x
    · obtain ⟨j,e⟩ := goal x p
      exact ⟨j,fun _ => e⟩
    exact ⟨0,fun a => (p a).elim⟩
  choose f hf using h
  let m := (∑ x ∈ sieve t, f x)+1
  refine ⟨m,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  have pos : 0<x := by have := (mem_filter.mp a).2.2.1; omega
  have u : f x < m := Nat.lt_succ_of_le
    (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) a)
  exact b ⟨f x,u⟩ (hf x pos)

end
end Collatz.P.S0232Aux

open Collatz.P.S0232Aux in
theorem Collatz.P.S0232 : Collatz.S.S0232 := by
  intro goal
  apply sparse_suffices
  intro a
  obtain ⟨m,h⟩ := verify goal a
  exact ⟨0,m,by simp [h]⟩
