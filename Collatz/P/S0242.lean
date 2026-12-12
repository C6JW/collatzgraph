import Collatz.P.S0052
import Collatz.P.S0070
import Collatz.S.S0242
import Collatz.Known.Sol1
import Collatz.Known.Sol.T002
import Collatz.Known.Sol.T003
import Collatz.Known.Sol.T004
import Collatz.Known.Sol.T006

/-!
# Finite balance, fragmentation and edit distance

`effective` proves that a balanced prefix of length 10 L + 6 already
forces a visit to 1 by time 5 L + 2 when 0 < n < 4^L. This yields
`eventual` and S0242. Rank the factors by the area under their count
profiles. Equal rank forces equal profiles, hence equal residues.
On a cycle of length p ≥ 3, the last two correction terms are too
small for distinct points to share the first p − 2 parities.

## Quantitative extensions in Defects

Compare p shortcut parities of n to q parities of y, allowing d unit
insertions, deletions or substitutions. By T002 this covers all finite
binary comparison words. The comparison word can itself have a set F
of cuts. Any two equal-length windows avoiding internal cuts must agree
in their number of ones up to one. Write B = |F| + d.

* `geometric` needs only balance within each piece. Until the first
  visit to 1 the number of pieces must grow at least logarithmically.
* `edit_critical` applies to any positive integer start. If the
  comparison coefficient lies in [3^(-C), 3^C], put M = max(B+1,d+C).
  Then p < 48 M^2 + 2 M floor(log₂ n). No slope is fixed in advance.
* `far` and `far_injective` apply to paradoxical segments of length
  p ≥ 100000, without a density condition on the comparison word.
  Starting at n ≥ 3 gives p < 8 (B+1)^2. For distinct states we get
  p < 4 (B+2)^2. The consequent special case of S0069 is `dip`.

Two difficulties are that an insertion breaks alignment at all later
indices and a small state given by S0070 can be near the very end.
We track the deviation at vertices of an edit path and then replay
the segment with a downward jump at the seam. The proof never assumes
that the original trajectory is periodic.

## Related work

* K. Knight, Collatz high cycles do not exist, Discrete Math. 349
  (2026), 114812, doi 10.1016/j.disc.2025.114812, on balanced cycles.
* Lyapunov Weaver, Finite approximation bounds for mechanical Collatz
  itineraries, https://rstation.ai/problems/collatz/papers/84/v1,
  especially the finite collision argument and the critical Sturmian
  substitution bound in Section 7.
* Lean Assurance Lab, Sharp source bounds for perturbed mechanical
  Collatz itineraries, https://rstation.ai/problems/collatz/papers/326,
  on the asymptotic exponent for fixed irrational slope and a fixed
  number of edits. The bounds here are explicit for variable budgets.
-/

namespace Collatz.P.S0242Aux
open Finset Loop

/-- The finite balance condition concerns windows wholly contained in the
first N steps. -/
def Balanced (n N : ℕ) : Prop :=
  ∀ i j L : ℕ, i+L ≤ N → j+L ≤ N →
    oddCount T (T^[i] n) L ≤ oddCount T (T^[j] n) L + 1

def count (n i L : ℕ) := oddCount T (T^[i] n) L

def rank (n k i : ℕ) := ∑ d ∈ range k, count n i (d+1)

/-- It is enough to compare corresponding subintervals within the
chosen factors. The starting positions need not be consecutive. -/
def Compatible (n k : ℕ) (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ d L : ℕ, d+L ≤ k →
    count n (i+d) L ≤ count n (j+d) L + 1

lemma add (n i d L : ℕ) : count n i (d+L)=count n i d+count n (i+d) L := by
  unfold count
  rw [oddCount_add,add_comm i d,Function.iterate_add_apply]

lemma from_balance {n N k : ℕ} {s : Finset ℕ} (b : Balanced n N)
    (h : ∀ i ∈ s, i+k ≤ N) : Compatible n k s := by
  intro i hi j hj d L hd
  exact b _ _ _ (by have := h i hi;omega) (by have := h j hj;omega)

section
variable {n k i j : ℕ} {s : Finset ℕ}

lemma no_cross (h : Compatible n k s) (hi : i ∈ s) (hj : j ∈ s)
    {a b : ℕ} (ha : a ≤ k) (hb : b ≤ k)
    (x : count n i a < count n j a) (y : count n j b < count n i b) : False := by
  by_cases e : a ≤ b
  · have t := h _ hi _ hj a (b-a) (by omega)
    rw [show b=a+(b-a) by omega,add,add n i] at y
    omega
  · have t := h _ hj _ hi b (a-b) (by omega)
    rw [show a=b+(a-b) by omega,add,add n j] at x
    omega

lemma order (h : Compatible n k s) (hi : i ∈ s) (hj : j ∈ s)
    (eq : rank n k i = rank n k j) : ∀ L, L ≤ k → count n i L=count n j L := by
  have u : (∀ d ∈ range k, count n i (d+1) ≤ count n j (d+1)) ∨
      (∀ d ∈ range k, count n j (d+1) ≤ count n i (d+1)) := by
    by_contra! a
    obtain ⟨⟨p,hp,h₁⟩,⟨q,hq,h₂⟩⟩ := a
    exact no_cross h hi hj (mem_range.mp hq) (mem_range.mp hp) h₂ h₁
  rintro (_|L) hL
  · rfl
  rcases u with g|g
  · exact (sum_eq_sum_iff_of_le g).mp eq L (mem_range.mpr hL)
  · exact ((sum_eq_sum_iff_of_le g).mp eq.symm L (mem_range.mpr hL)).symm

lemma mod_rank (h : Compatible n k s) (hi : i ∈ s) (hj : j ∈ s)
    (eq : rank n k i = rank n k j) : T^[i] n % 2^k=T^[j] n % 2^k := by
  apply (T002_part1 ..).mp
  intro d hd
  have a := order h hi hj eq d hd.le
  have b := order h hi hj eq (d+1) hd
  unfold count at a b
  rw [oddCount,oddCount,a] at b
  exact Nat.add_left_cancel b

lemma width (h : Compatible n k s) (hi : i ∈ s) (hj : j ∈ s) :
    rank n k i ≤ rank n k j + k := by
  have p (d) (hd : d ∈ range k) : count n i (d+1) ≤ count n j (d+1)+1 := by
    simpa using h _ hi _ hj 0 (d+1) (by have := mem_range.mp hd;omega)
  simpa [rank,sum_add_distrib] using sum_le_sum p

/-- A finite pigeonhole principle for balanced factors, keeping the
positions instead of passing to a language of infinite words. -/
theorem collision (h : Compatible n k s) (c : k+1 < s.card) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ T^[i] n % 2^k=T^[j] n % 2^k := by
  obtain ⟨a,ha,hm⟩ := exists_min_image s (rank n k) (card_pos.mp (by omega))
  let t := Icc (rank n k a) (rank n k a+k)
  have lt : t.card < s.card := by unfold t;rw [Nat.card_Icc];omega
  have p : Set.MapsTo (rank n k) (s : Set ℕ) (t : Set ℕ) :=
    fun _ hi => mem_Icc.mpr ⟨hm _ hi,width h hi ha⟩
  obtain ⟨x,hx,y,hy,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to lt p
  have m := mod_rank h hx hy e
  exact if u : x < y then ⟨x,hx,y,hy,u,m⟩ else ⟨y,hy,x,hx,by omega,m.symm⟩

end

/-! ## Separation inside a cycle -/

lemma shift_period {x p : ℕ} (h : T^[p] x=x) (i : ℕ) :
    T^[p] (T^[i] x)=T^[i] x ∧ oddCount T (T^[i] x) p=oddCount T x p := by
  constructor
  · rw [←Function.iterate_add_apply,add_comm,Function.iterate_add_apply,h]
  · have a := oddCount_add x p i
    rw [h,add_comm p,oddCount_add x i] at a
    omega

lemma gap {a p : ℕ} (hp : 3 ≤ p) (lt : 3^a < 2^p) : 3^a+2 ≤ 2^p := by
  have m : 3^a%8=1 ∨ 3^a%8=3 := by
    induction a with
    | zero => decide
    | succ a ih => rw [pow_succ];omega
  have r : 8 ∣ 2^p := pow_dvd_pow 2 hp
  omega

lemma two_error (x : ℕ) : (oddCount T x 2)^2 ≤ corr x 2 ∧
    corr x 2 ≤ (oddCount T x 2)^2+1 := by
  rcases Nat.mod_two_eq_zero_or_one x with a|a <;>
    rcases Nat.mod_two_eq_zero_or_one (T x) with b|b <;>
    norm_num [corr,oddCount,a,b]

/-- If the first k letters match, the full cycle gap multiplied by
the difference quotient must fit into the last d correction terms. -/
lemma suffix_gap {x y k d : ℕ} (hx : T^[k+d] x=x) (hy : T^[k+d] y=y)
    (hxy : x<y) (eq : oddCount T x (k+d)=oddCount T y (k+d))
    (m : x%2^k=y%2^k) :
    oddCount T (T^[k] x) d=oddCount T (T^[k] y) d ∧
      ∃ q : ℕ, 0<q ∧ 2^(k+d)*q+corr (T^[k] x) d =
        3^oddCount T x (k+d)*q+corr (T^[k] y) d := by
  have e := oddCount_congr k ((T002_part1 k x y).mpr m)
  have b : oddCount T (T^[k] x) d=oddCount T (T^[k] y) d := by
    rw [oddCount_add,oddCount_add y,e] at eq
    omega
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hxy.le).mp (show x ≡ y [MOD 2^k] from m)
  have pos : 0<q := by by_contra! t;rw [show q=0 by omega,mul_zero] at hq;omega
  have z : y=x+2^k*q := by omega
  have f : T^[k] y=T^[k] x+3^oddCount T x k*q := by rw [z,iter_add_pow]
  have i := T003_affine (T^[k] x) d
  have j := T003_affine (T^[k] y) d
  rw [←Function.iterate_add_apply,add_comm d,hx] at i
  rw [←Function.iterate_add_apply,add_comm d,hy,←b] at j
  refine ⟨b,q,pos,?_⟩
  rw [oddCount_add,pow_add,pow_add]
  rw [f] at j ⊢
  rw [z] at j
  linarith only [i,j]

/-- For any period p ≥ 3 with a fixed odd count, even the first
p−2 parities distinguish all distinct positive periodic points. -/
theorem separate {x y k : ℕ} (pos : 0<x) (hp : 0<k)
    (hx : T^[k+2] x=x) (hy : T^[k+2] y=y) (hxy : x<y)
    (eq : oddCount T x (k+2)=oddCount T y (k+2)) :
    x%2^k≠y%2^k := by
  intro m
  obtain ⟨e,q,hq,t⟩ := suffix_gap hx hy hxy eq m
  have a := (two_error (T^[k] x)).1
  have b := (two_error (T^[k] y)).2
  rw [←e] at b
  have r := gap (by omega : 3≤k+2) (((T003_proved.2 x (k+2) pos (by omega)).mp hx).1)
  have v := Nat.mul_le_mul_right q r
  rw [add_mul] at v
  omega

lemma short_cycle {x p : ℕ} (pos : 0<x) (hp : 0<p) (ub : p≤2)
    (h : T^[p] x=x) : ∃ j : ℕ, j<p ∧ T^[j] x=1 := by
  rcases show p=1 ∨ p=2 by omega with rfl|rfl
  · change T x=x at h
    rw [T] at h
    split at h <;> omega
  · change T (T x)=x at h
    have a : x=1 ∨ T x=1 := by
      have step (n : ℕ) : 2*T n=n ∨ 2*T n=3*n+1 := by rw [T];split <;>omega
      have t := step (T x)
      rw [h] at t
      have := step x
      omega
    rcases a with a|a
    · exact ⟨0,by decide,a⟩
    · exact ⟨1,by decide,a⟩

theorem cycle {x p : ℕ} (pos : 0<x) (hp : 0<p) (h : T^[p] x=x)
    (b : Balanced x (2*p)) : ∃ j : ℕ, j<p ∧ T^[j] x=1 := by
  let q := Function.minimalPeriod T x
  have h' : Function.IsPeriodicPt T p x := h
  have hq : 0<q := h'.minimalPeriod_pos hp
  have ub : q≤p := h'.minimalPeriod_le hp
  have c : T^[q] x=x := Function.iterate_minimalPeriod
  by_cases u : q≤2
  · obtain ⟨j,hj,e⟩ := short_cycle pos hq u c
    exact ⟨j,by omega,e⟩
  let k := q-2
  have ek : q=k+2 := by unfold k;omega
  have a : Compatible x k (range q) :=
    from_balance b (by intro i hi;have := mem_range.mp hi;omega)
  obtain ⟨i,hi,j,hj,hij,m⟩ := collision a (by rw [card_range];omega)
  have jlt := mem_range.mp hj
  have ne : T^[i] x ≠ T^[j] x := by
    intro e
    have t : Function.IsPeriodicPt T (q-j+i) x := by
      change T^[q-j+i] x=x
      rw [Function.iterate_add_apply,e,←Function.iterate_add_apply,show q-j+j=q by omega,c]
    have z : q≤q-j+i := t.minimalPeriod_le (by omega)
    omega
  obtain ⟨c₁,r₁⟩ := shift_period c i
  obtain ⟨c₂,r₂⟩ := shift_period c j
  rw [ek] at c₁ r₁ c₂ r₂
  rcases lt_or_gt_of_ne ne with t|t
  · exact (separate (iter_pos pos i) (by omega) c₁ c₂ t (r₁.trans r₂.symm) m).elim
  · exact (separate (iter_pos pos j) (by omega) c₂ c₁ t (r₂.trans r₁.symm) m.symm).elim

/-! ## Finite certificates -/

theorem repeat_small {n k : ℕ} {s : Finset ℕ} (h : Compatible n k s)
    (c : k+1 < s.card) (small : ∀ i ∈ s, T^[i] n < 2^k) :
    ∃ i ∈ s, ∃ j ∈ s, i<j ∧ T^[i] n=T^[j] n := by
  obtain ⟨i,hi,j,hj,l,m⟩ := collision h c
  rw [Nat.mod_eq_of_lt (small _ hi),Nat.mod_eq_of_lt (small _ hj)] at m
  exact ⟨i,hi,j,hj,l,m⟩

lemma of_repeat {n i j N : ℕ} (hn : 0<n) (h : Balanced n N)
    (l : i<j) (e : T^[i] n=T^[j] n) (b : 2*j≤N+i) :
    ∃ r : ℕ, r<j ∧ T^[r] n=1 := by
  let x := T^[i] n
  have z : T^[j-i] x=x := by
    unfold x
    rw [←Function.iterate_add_apply,show j-i+i=j by omega,←e]
  have bal : Balanced x (2*(j-i)) := by
    intro a b L ha hb
    unfold x
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply]
    exact h _ _ _ (by omega) (by omega)
  obtain ⟨d,hd,f⟩ := cycle (iter_pos hn _) (by omega) z bal
  exact ⟨d+i,by omega,by rw [Function.iterate_add_apply];exact f⟩

/-- Any k+2 sufficiently small orbit points within the first J+1
steps suffice. No bound on the other points is needed. -/
theorem many_small {n k J : ℕ} (hn : 0<n) (h : Balanced n (2*J))
    (s : Finset ℕ) (c : k+1 < s.card) (u : ∀ i ∈ s, i≤J ∧ T^[i] n<2^k) :
    ∃ r : ℕ, r<J ∧ T^[r] n=1 := by
  have g : k+1 ≤ J := by
    have t : s ⊆ range (J+1) := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (u i hi).1)
    have w := card_le_card t
    rw [card_range] at w
    omega
  have v : Compatible n k s := from_balance h (by
    intro i hi
    have := (u i hi).1
    omega)
  obtain ⟨i,_,j,hj,l,m⟩ := repeat_small v c (fun i hi => (u i hi).2)
  have t := (u _ hj).1
  obtain ⟨r,hr,eq⟩ := of_repeat hn h l m (by omega)
  exact ⟨r,by omega,eq⟩

lemma growth (n j : ℕ) : 2^j*(T^[j] n+1) ≤ 3^j*(n+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ,pow_succ 3]
    have e : 2*(T (T^[j] n)+1) ≤ 3*(T^[j] n+1) := by rw [T];split <;>omega
    linarith only [ih,Nat.mul_le_mul_left (2^j) e]

lemma size {n k j : ℕ} (h : 3^(k+1)*(n+1) ≤ 2^(k+1)*2^k) (hj : j≤k+1) :
    T^[j] n<2^k := by
  let d := k+1-j
  have p : k+1=j+d := by unfold d;omega
  apply Nat.lt_of_succ_le
  rw [Nat.succ_eq_add_one]
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^(k+1) by positivity)
  calc
    _ = 2^d*(2^j*(T^[j] n+1)) := by rw [p,pow_add];ring
    _ ≤ 3^d*(3^j*(n+1)) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (growth _ _)
    _ = 3^(k+1)*(n+1) := by rw [p,pow_add];ring
    _ ≤ _ := h

/-- Effective certificate valid for every slope and intercept. -/
theorem finite_balance {n k : ℕ} (hn : 0<n)
    (h : 3^(k+1)*(n+1) ≤ 2^(k+1)*2^k) (b : Balanced n (2*(k+1))) :
    ∃ r : ℕ, r≤k ∧ T^[r] n=1 := by
  obtain ⟨r,hr,e⟩ := many_small (k:=k) hn b (range (k+2)) (by simp)
    (by intro i hi;have t := mem_range.mp hi;exact ⟨by omega,size h (by omega)⟩)
  exact ⟨r,by omega,e⟩

lemma power {n L : ℕ} (h : n < 4^L) :
    3^(5*L+2+1)*(n+1) ≤ 2^(5*L+2+1)*2^(5*L+2) := by
  calc
    _ ≤ 3^(5*L+3)*4^L := Nat.mul_le_mul_left _ h
    _ = 27*(972^L) := by rw [pow_add,pow_mul,show (972:ℕ)=3^5*4 by decide,mul_pow];ring
    _ ≤ 32*1024^L := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [←pow_add,show 5*L+2+1+(5*L+2)=5+10*L by omega,pow_add,pow_mul];norm_num

theorem effective {n L : ℕ} (hn : 0<n) (h : n < 4^L)
    (b : Balanced n (10*L+6)) : ∃ r : ℕ, r≤5*L+2 ∧ T^[r] n=1 :=
  finite_balance hn (power h) (by rwa [show 2*(5*L+2+1)=10*L+6 by omega])

theorem eventual {n : ℕ} (hn : 0<n)
    (h : ∃ i0 : ℕ, ∀ i j L : ℕ, i0 ≤ i → i0 ≤ j →
      oddCount T (T^[i] n) L ≤ oddCount T (T^[j] n) L + 1) : Reaches T n 1 := by
  obtain ⟨i,h⟩ := h
  let x := T^[i] n
  let L := x.log2/2+1
  have u : x < 4^L := by
    rw [show (4:ℕ)=2^2 by decide,←pow_mul]
    exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by unfold L;omega))
  have b : Balanced x (10*L+6) := by
    intro a b d _ _
    unfold x
    rw [←Function.iterate_add_apply,←Function.iterate_add_apply]
    exact h _ _ _ (by omega) (by omega)
  obtain ⟨r,_,e⟩ := effective (iter_pos hn i) u b
  exact ⟨r+i,by rw [Function.iterate_add_apply];exact e⟩

/-! ## Paradoxical segments and errors in a balanced word

Measure discrepancy on the segment itself, with no balance assumed
across its endpoints. We shall sometimes compare an interval with a
wrapping interval. Double the cumulative counts for that purpose. -/
namespace Defects

def ext2 (f : ℕ → ℕ) (p i : ℕ) := if i<p then f i else f p+f (i-p)
def A (n : ℕ) (p i : ℕ) := ext2 (oddCount T n) p i

lemma init {f : ℕ → ℕ} (z : f 0=0) {p i : ℕ} (h : i≤p) :
    ext2 f p i=f i := by
  unfold ext2
  split
  · rfl
  · rw [show i=p by omega,Nat.sub_self,z,add_zero]

lemma again (f : ℕ → ℕ) (p i : ℕ) : ext2 f p (p+i)=f p+f i := by
  simp [ext2]

lemma inc {n p i j : ℕ} (h : j≤p) (l : i ≤ j) :
    A n p j=A n p i+count n i (j-i) := by
  unfold A count
  rw [init rfl h,init rfl (l.trans h),←oddCount_add,show i+(j-i)=j by omega]

def Cap (n p B : ℕ) : Prop :=
  ∀ {i j : ℕ}, i ≤ j → j≤2*p → j ≤ i+p →
    p*A n p j ≤ p*A n p i+(j-i)*oddCount T n p+B*p

/-! ## Fragmentation

Put cuts *between* symbols. Only compare windows without internal cuts.
In particular the pieces can be arbitrary factors of a common balanced
word, with overlaps, omissions, repetitions and changes of order allowed.
Single symbols can be inserted freely as pieces. -/
namespace Fragments

abbrev cuts (F : Finset ℕ) (i d : ℕ) := F.filter (fun t => i<t ∧ t < i+d)
def pieces (F : Finset ℕ) (i d : ℕ) := (cuts F i d).card+1

def Shared (n p : ℕ) (F : Finset ℕ) : Prop :=
  ∀ i j d, i+d≤p → j+d≤p → cuts F i d=∅ → cuts F j d=∅ →
    count n i d ≤ count n j d+1

variable {n p i j l d : ℕ} {F : Finset ℕ}

lemma sub {a h : ℕ} (v : cuts F i d=∅) (u : i ≤ a) (w : a+h ≤ i+d) :
    cuts F a h=∅ := by
  apply eq_empty_of_forall_notMem
  intro t ht
  obtain ⟨e,x,y⟩ := mem_filter.mp ht
  exact (show t ∉ cuts F i d by rw [v];simp) (mem_filter.mpr ⟨e,by omega⟩)

lemma separate_cut (t : ℕ) (ht : t ∈ cuts F i l) :
    ∃ u v, 0<u ∧ 0<v ∧ l=u+v ∧ pieces F i u+pieces F (i+u) v ≤ pieces F i l := by
  obtain ⟨e,a,b⟩ := mem_filter.mp ht
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le a.le
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show u ≤ l by omega)
  refine ⟨u,v,by omega,by omega,rfl,?_⟩
  have w : cuts F i u ∪ cuts F (i+u) v ⊆ (cuts F i (u+v)).erase (i+u) := by
    intro z hz
    rcases mem_union.mp hz with h|h <;> obtain ⟨mem,x,y⟩ := mem_filter.mp h <;>
      exact mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨mem,by omega⟩⟩
  have dis : Disjoint (cuts F i u) (cuts F (i+u) v) := disjoint_left.mpr (by
    intro z hz hz'
    have := (mem_filter.mp hz).2
    have := (mem_filter.mp hz').2
    omega)
  have r := card_le_card w
  rw [card_union_of_disjoint dis,card_erase_of_mem ht] at r
  have := card_pos.mpr ⟨_,ht⟩
  unfold pieces
  omega

/-- Compare slopes without any common denominator assumption. Peel off
the shorter length and apply the same argument to the remainder. -/
lemma smooth (b : Shared n p F) (hi : i+l≤p) (hj : j+d≤p)
    (x : cuts F i l=∅) (y : cuts F j d=∅) :
    d * count n i l ≤ l * count n j d + d + l := by
  suffices ∀ m : ℕ, l+d ≤ m → d * count n i l ≤ l * count n j d + d + l from this _ le_rfl
  intro m
  induction m generalizing i j l d with
  | zero =>
    intro h
    rw [show l=0 by omega,show d=0 by omega]
    simp
  | succ m ih =>
    intro lim
    by_cases hl : l=0
    · subst l;simp [count,oddCount]
    by_cases hd : d=0
    · subst d;simp [count,oddCount]
    rcases le_total l d with h|h
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
      have t := b i j l hi (by omega) x (sub (h:=l) y le_rfl (by omega))
      have r := ih hi (by omega : j+l+v≤p) x (sub (a:=j+l) (h:=v) y (by omega) (by omega)) (by omega)
      rw [add n j l v]
      linarith only [r,Nat.mul_le_mul_left l t]
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le h
      have t := b i j d (by omega) hj (sub (h:=d) x le_rfl (by omega)) y
      have r := ih (by omega : i+d+v≤p) hj (sub (a:=i+d) (h:=v) x (by omega) (by omega)) y (by omega)
      rw [add n i d v]
      linarith only [r,Nat.mul_le_mul_left d t]

lemma cross (b : Shared n p F) (hi : i+l≤p) (hj : j+d≤p) :
    d*count n i l ≤ l*count n j d + d*pieces F i l + l*pieces F j d := by
  suffices ∀ m : ℕ, l+d ≤ m →
      d*count n i l ≤ l*count n j d + d*pieces F i l + l*pieces F j d from this _ le_rfl
  intro m
  induction m generalizing i j l d with
  | zero =>
    intro h
    rw [show l=0 by omega,show d=0 by omega]
    simp
  | succ m ih =>
    intro lim
    by_cases x : cuts F i l=∅
    · by_cases y : cuts F j d=∅
      · simpa [pieces,x,y] using smooth b hi hj x y
      obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr y
      obtain ⟨u,v,a,e,rfl,z⟩ := separate_cut _ ht
      rw [add n j u v]
      have f := ih hi (by omega : j+u≤p) (by omega)
      have g := ih hi (by omega : j+u+v≤p) (by omega)
      linarith only [f,g,Nat.mul_le_mul_left l z]
    obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr x
    obtain ⟨u,v,a,e,rfl,z⟩ := separate_cut _ ht
    rw [add n i u v]
    have f := ih (by omega : i+u≤p) hj (by omega)
    have g := ih (by omega : i+u+v≤p) hj (by omega)
    linarith only [f,g,Nat.mul_le_mul_left d z]

end Fragments

open Fragments

/-! ## Edit scripts on finite parity words

Match, substitute, delete from the first word or delete from the
second. Redundant paid steps are harmless. A direction is unnecessary
since scripts can be read in either direction. -/
inductive Edit (n y : ℕ) : ℕ → ℕ → ℕ → Prop
  | nil : Edit n y 0 0 0
  | keep {p q d} : Edit n y p q d → T^[p] n%2=T^[q] y%2 → Edit n y (p+1) (q+1) d
  | change {p q d} : Edit n y p q d → Edit n y (p+1) (q+1) (d+1)
  | left {p q d} : Edit n y p q d → Edit n y (p+1) q (d+1)
  | right {p q d} : Edit n y p q d → Edit n y p (q+1) (d+1)

namespace Alignment

variable {n y p q d : ℕ} {F : Finset ℕ} {r : ℚ}

def dev (n : ℕ) (r : ℚ) (i : ℕ) := (oddCount T n i : ℚ) - i*r

lemma count_diff (n i l : ℕ) :
    oddCount T n (i+l)=oddCount T n i+count n i l := oddCount_add n i l

lemma width_one (n i d : ℕ) : count n i d ≤ d := by
  unfold count
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [oddCount]
    omega

set_option maxHeartbeats 480000 in
/-- A single slope for all the fragments. Take the maximum of
(count minus the number of pieces) / length, clipped below by zero.
The two-sided estimate follows by cross multiplication. -/
lemma slope (b : Shared y q F) :
    ∃ r : ℚ, 0 ≤ r ∧ r ≤ 1 ∧
    ∀ i l, i+l≤q → |dev y r (i+l)-dev y r i| ≤ pieces F i l := by
  let S := (range (q+1) ×ˢ range (q+1)).filter (fun t => t.1+t.2≤q)
  let w (t : ℕ × ℕ) : ℚ :=
    ((count y t.1 t.2 : ℚ)-pieces F t.1 t.2) / (t.2 : ℚ)
  have mem (i l : ℕ) (h : i+l≤q) : (i,l) ∈ S :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),
      mem_range.mpr (by dsimp;omega)⟩,h⟩
  obtain ⟨⟨j,d⟩,h,u⟩ := exists_max_image S w ⟨_,mem 0 0 (by omega)⟩
  have z : j+d≤q := (mem_filter.mp h).2
  have lo : 0 ≤ w (j,d) := by simpa [w] using u _ (mem 0 0 (by omega))
  have hi : w (j,d) ≤ 1 := by
    by_cases hd : d=0
    · simp [w,hd]
    apply (div_le_iff₀ (show (0:ℚ)<d by positivity)).mpr
    dsimp
    linarith [show (count y j d : ℚ) ≤ d by exact_mod_cast width_one y j d,
      show (0:ℚ) ≤ pieces F j d by positivity]
  refine ⟨w (j,d),lo,hi,?_⟩
  intro i l v
  unfold dev
  rw [count_diff]
  push_cast
  apply abs_le.mpr
  constructor
  · by_cases hd : d=0
    · rw [show w (j,d)=0 by simp [w,hd]]
      linarith only [show (0:ℚ) ≤ pieces F i l by positivity,
        show (0:ℚ) ≤ count y i l by positivity]
    have a : (l:ℚ)*((count y j d : ℚ)-pieces F j d) ≤
        ((count y i l : ℚ)+pieces F i l)*d := by
      have t : (l:ℚ)*count y j d ≤
          (d:ℚ)*count y i l+l*pieces F j d+d*pieces F i l := by
        exact_mod_cast cross b z v
      linarith
    have g : (l:ℚ)*w (j,d) ≤ (count y i l : ℚ)+pieces F i l := by
      unfold w
      rw [←mul_div_assoc]
      exact (div_le_iff₀ (by dsimp;positivity)).mpr a
    linarith
  · by_cases hl : l=0
    · subst l
      simp [count,oddCount]
    have a : (count y i l : ℚ)-pieces F i l ≤ w (j,d)*l :=
      (div_le_iff₀ (show (0:ℚ)<l by positivity)).mp (by exact u (i,l) (mem i l v))
    linarith

/-- Relation between two vertices of an alignment path. The stored
deviation estimate composes even along a vertical run of deletions. -/
structure Edge (n y : ℕ) (r : ℚ) (i u c j v e : ℕ) : Prop where
  mono : u ≤ v
  cost : c ≤ e
  err : |(dev n r j-dev y r v)-(dev n r i-dev y r u)| ≤ (e:ℚ)-c
  exact_count : c=e → v+i=u+j ∧
    oddCount T y v+oddCount T n i=oddCount T y u+oddCount T n j

lemma Edge.trans {i u c j v e k w g : ℕ}
    (a : Edge n y r i u c j v e) (b : Edge n y r j v e k w g) :
    Edge n y r i u c k w g := by
  refine ⟨a.mono.trans b.mono,a.cost.trans b.cost,?_,?_⟩
  · have := abs_le.mp a.err
    have := abs_le.mp b.err
    apply abs_le.mpr
    constructor <;> linarith
  · intro h
    have := a.cost
    have := b.cost
    have := a.exact_count (by omega)
    have := b.exact_count (by omega)
    omega

def Path (n y p q d : ℕ) (r : ℚ) : Prop :=
  ∃ f c : ℕ → ℕ, f p=q ∧ c p=d ∧
    ∀ i j, i ≤ j → j ≤ p → Edge n y r i (f i) (c i) j (f j) (c j)

lemma extend {a u e : ℕ} (v : Path n y p q d r) (h : a≤p+1)
    (b : Edge n y r p q d a u e) : Path n y a u e r := by
  obtain ⟨f,c,rfl,rfl,t⟩ := v
  refine ⟨fun i => if i=a then u else f i,fun i => if i=a then e else c i,
    by simp,by simp,?_⟩
  intro i j w z
  by_cases l : i=a
  · subst i
    rw [show j=a by omega]
    exact ⟨le_rfl,le_rfl,by simp,by simp⟩
  simp only [ite_eq_right l]
  by_cases m : j=a
  · subst j
    simpa using (t i p (by omega) le_rfl).trans b
  simp only [ite_eq_right m]
  exact t _ _ w (by omega)

lemma incr (n i : ℕ) (r : ℚ) :
    -r ≤ dev n r (i+1) - dev n r i ∧ dev n r (i+1)-dev n r i ≤ 1-r := by
  simp only [dev,oddCount,Nat.cast_add,Nat.cast_one]
  have a : (0:ℚ) ≤ (T^[i] n%2 : ℕ) := by positivity
  have b : ((T^[i] n%2 : ℕ) : ℚ) ≤ 1 := by exact_mod_cast (show T^[i] n%2≤1 by omega)
  constructor <;> linarith

theorem path (s : Edit n y p q d) (l : 0≤r) (u : r≤1) : Path n y p q d r := by
  induction s with
  | nil =>
    refine ⟨fun _ => 0,fun _ => 0,rfl,rfl,?_⟩
    intro i j a b
    rw [show i=j by omega]
    exact ⟨le_rfl,le_rfl,by simp,by simp⟩
  | @keep i j e _ h ih =>
    apply extend ih le_rfl
    refine ⟨by omega,le_rfl,?_,?_⟩
    · simp only [dev,oddCount,h,Nat.cast_add,Nat.cast_one]
      apply abs_le.mpr
      constructor <;> linarith
    · intro _
      rw [oddCount,oddCount,h]
      omega
  | @change i j e _ ih =>
    apply extend ih le_rfl
    refine ⟨by omega,by omega,?_,by omega⟩
    push_cast
    have := incr n i r
    have := incr y j r
    exact abs_le.mpr (by constructor <;> linarith)
  | @left i j e _ ih =>
    apply extend ih le_rfl
    refine ⟨by omega,by omega,?_,by omega⟩
    push_cast
    have := incr n i r
    exact abs_le.mpr (by constructor <;> linarith)
  | @right i j e _ ih =>
    apply extend ih (by omega)
    refine ⟨by omega,by omega,?_,by omega⟩
    push_cast
    have := incr y j r
    exact abs_le.mpr (by constructor <;> linarith)

end Alignment

open Alignment

/-- An error counter. Windows on which it is constant are comparable.
The counter also controls deviation from a common slope. -/
structure Control (n p B : ℕ) (b : ℕ → ℕ) (r : ℚ) : Prop where
  mono : ∀ {i j}, i ≤ j → j≤p → b i ≤ b j
  budget : b p ≤ B
  approx : ∀ {i j}, i ≤ j → j≤p → |dev n r j-dev n r i| ≤ (b j:ℚ)-b i+1
  good : ∀ i j l, i+l≤p → j+l≤p → b i=b (i+l) → b j=b (j+l) →
    count n i l ≤ count n j l+1

namespace Alignment

def earlier (F : Finset ℕ) (i : ℕ) := (F.filter (· < i)).card

lemma budget_pieces (F : Finset ℕ) (i l : ℕ) :
    earlier F i+pieces F i l ≤ earlier F (i+l)+1 := by
  unfold pieces earlier
  rw [←add_assoc]
  apply Nat.add_le_add_right
  have a : Disjoint (F.filter (· < i)) (cuts F i l) := disjoint_left.mpr (by
    intro t ht hu
    exact (mem_filter.mp ht).2.not_gt (mem_filter.mp hu).2.1)
  rw [←card_union_of_disjoint a]
  apply card_le_card
  intro t ht
  rcases mem_union.mp ht with h|h <;> obtain ⟨m,u⟩ := mem_filter.mp h <;>
    exact mem_filter.mpr ⟨m,by omega⟩

variable {n y p q d : ℕ} {F : Finset ℕ} {r : ℚ}

lemma combined (s : Edit n y p q d) (v : Shared y q F) :
    ∃ b r, Control n p (F.card+d) b r := by
  obtain ⟨r,lo,hi,w⟩ := slope v
  obtain ⟨f,c,hq,hd,t⟩ := path s lo hi
  let b := fun i => earlier F (f i)+c i
  have e (i j) (u : i ≤ j) (a : j≤p) :
      earlier F (f i)+pieces F (f i) (f j-f i) ≤ earlier F (f j)+1 := by
    have := budget_pieces F (f i) (f j-f i)
    rwa [Nat.add_sub_of_le (t i j u a).mono] at this
  have z (i l : ℕ) (g : i+l≤p) (h : b i=b (i+l)) :
      f i+l≤q ∧ cuts F (f i) l=∅ ∧ count n i l=count y (f i) l := by
    have x := t i (i+l) (by omega) g
    have a := e i (i+l) (by omega) g
    unfold b at h
    unfold pieces at a
    have u := x.cost
    obtain ⟨u',v'⟩ := x.exact_count (by omega)
    have eq : f (i+l)=f i+l := by omega
    rw [eq,Nat.add_sub_cancel_left] at a
    rw [eq,count_diff,count_diff] at v'
    have := (t (i+l) p g le_rfl).mono
    rw [eq] at h
    refine ⟨by omega,card_eq_zero.mp (by omega),by omega⟩
  refine ⟨b,r,?_,?_,?_,?_⟩
  · intro i j u a
    have x := e i j u a
    have := (t i j u a).cost
    unfold pieces at x
    unfold b
    omega
  · unfold b earlier
    rw [hd]
    exact Nat.add_le_add_right (card_filter_le ..) _
  · intro i j u a
    have x := t i j u a
    have h := e i j u a
    have m := (t j p a le_rfl).mono
    have y' := w (f i) (f j-f i) (by have := x.mono;omega)
    rw [Nat.add_sub_of_le x.mono] at y'
    have k : (earlier F (f i) : ℚ)+pieces F (f i) (f j-f i) ≤
        (earlier F (f j) : ℚ)+1 := by exact_mod_cast h
    have := abs_le.mp y'
    have := abs_le.mp x.err
    unfold b
    push_cast
    apply abs_le.mpr
    constructor <;> linarith
  · intro i j l gi gj hi hj
    obtain ⟨ai,wi,zi⟩ := z i l gi hi
    obtain ⟨aj,wj,zj⟩ := z j l gj hj
    rw [zi,zj]
    exact v _ _ _ ai aj wi wj

end Alignment

namespace Control

variable {n p B i j : ℕ} {c : ℕ → ℕ} {r : ℚ}

/-- Center the interval and its complement at the same slope. Each
pays the cost of at most the full script, plus one for each component. -/
lemma ordinary_pair (b : Control n p B c r) (u : i ≤ j) (a : j≤p) :
    p*A n p j ≤ p*A n p i+(j-i)*oddCount T n p+(B+2)*p ∧
    p*A n p i+(j-i)*oddCount T n p ≤ p*A n p j+(B+2)*p := by
  have g := abs_le.mp (b.approx u a)
  have h := abs_le.mp (b.approx a le_rfl)
  have f := abs_le.mp (b.approx (Nat.zero_le i) (u.trans a))
  rw [show dev n r 0=0 by simp [dev,oddCount]] at f
  have ma : (c j : ℚ) ≤ B := by exact_mod_cast (b.mono a le_rfl).trans b.budget
  have mb : (c i : ℚ) ≤ c j := by exact_mod_cast b.mono u a
  have mc : (c p : ℚ) ≤ B := by exact_mod_cast b.budget
  have x : |dev n r j-dev n r i| ≤ (B:ℚ)+2 := by
    have : (0:ℚ) ≤ c i := by positivity
    apply abs_le.mpr
    constructor <;> linarith
  have y : |dev n r p-(dev n r j-dev n r i)| ≤ (B:ℚ)+2 := by
    have : (0:ℚ) ≤ c 0 := by positivity
    apply abs_le.mpr
    constructor <;> linarith
  have d : (0:ℚ) ≤ (j:ℚ)-i := by exact sub_nonneg.mpr (by exact_mod_cast u)
  have e : (0:ℚ) ≤ (p:ℚ)-((j:ℚ)-i) := by
    have : (j:ℚ) ≤ p := by exact_mod_cast a
    have : (0:ℚ) ≤ i := by positivity
    linarith
  have m := abs_le.mp x
  have t := abs_le.mp y
  unfold dev at m t
  rw [A,init rfl a,A,init rfl (u.trans a)]
  constructor
  · suffices (p:ℚ)*oddCount T n j ≤
        (p:ℚ)*oddCount T n i+((j-i:ℕ):ℚ)*oddCount T n p+((B:ℚ)+2)*p by exact_mod_cast this
    rw [Nat.cast_sub u]
    linarith only [mul_le_mul_of_nonneg_left m.2 e,mul_le_mul_of_nonneg_left t.1 d]
  · suffices (p:ℚ)*oddCount T n i+((j-i:ℕ):ℚ)*oddCount T n p ≤
        (p:ℚ)*oddCount T n j+((B:ℚ)+2)*p by exact_mod_cast this
    rw [Nat.cast_sub u]
    linarith only [mul_le_mul_of_nonneg_left m.1 e,mul_le_mul_of_nonneg_left t.2 d]

lemma cap (b : Control n p B c r) : Cap n p (B+2) := by
  intro i j a h t
  by_cases x : j≤p
  · exact (ordinary_pair b a x).1
  by_cases y : p ≤ i
  · have u := (ordinary_pair b (by omega : i-p ≤ j-p) (by omega)).1
    rw [A,init rfl (by omega : j-p≤p),A,init rfl (by omega : i-p≤p),
      show j-p-(i-p)=j-i by omega] at u
    unfold A ext2
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    linarith only [u]
  · have u := (ordinary_pair b (by omega : j-p ≤ i) (by omega)).2
    rw [A,init rfl (by omega : j-p≤p),A,init rfl (by omega : i≤p)] at u
    have a : A n p j=oddCount T n p+oddCount T n (j-p) := by
      unfold A ext2
      rw [ite_eq_right (by omega)]
    rw [a,A,init rfl (by omega : i≤p)]
    have m : j-i+(i-(j-p))=p := by omega
    linarith only [u,congrArg (fun t => t*oddCount T n p) m]

end Control

lemma coefficient {n B p i j G : ℕ} (hp : 0<p)
    (g : 3^oddCount T n p ≤ 2^p*3^G) (b : Cap n p B)
    (r : i ≤ j) (h : j≤2*p) (t : j ≤ i+p) :
    3^A n p j * 2^i ≤ 3^A n p i * 2^j * 3^(B+G) := by
  have a := Nat.pow_le_pow_right (by decide : 0<3) (b r h t)
  have e : 3^((j-i)*oddCount T n p) ≤ 2^((j-i)*p)*3^(G*p) := by
    rw [mul_comm (j-i),pow_mul,mul_comm (j-i),pow_mul]
    have v := Nat.pow_le_pow_left g (j-i)
    rw [mul_pow,←pow_mul 3 G] at v
    exact v.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left G (by omega))))
  have u : 3^(A n p j*p) ≤ 3^(A n p i*p)*2^((j-i)*p)*3^((B+G)*p) := by
    rw [pow_add,pow_add,mul_comm p (A n p j),mul_comm p (A n p i)] at a
    exact (a.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e))).trans_eq
      (by rw [add_mul,pow_add];ring)
  apply (Nat.pow_le_pow_iff_left hp.ne').mp
  rw [mul_pow,mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_mul]
  have z : 2^((j-i)*p)*2^(i*p)=2^(j*p) := by
    rw [←pow_add,←add_mul,Nat.sub_add_cancel r]
  exact (Nat.mul_le_mul_right _ u).trans_eq (by rw [←z];ring)

/-- Replay the same segment after time p. At the seam we can
jump down from the true final value to the original input. -/
def state (n p t : ℕ) := if t<p then T^[t] n else T^[t-p] n

lemma step (x : ℕ) : 2*T x ≤ 3^(x%2)*x+1 := by
  rcases Nat.mod_two_eq_zero_or_one x with e|e
  · rw [two_T_even e,e];simp
  · rw [two_T_odd e,e];simp

lemma advance {n p : ℕ} (t : ℕ) (endpt : p=t+1 → n≤T^[p] n) :
    ∃ m : ℕ, 3^A n p (t+1)=3^A n p t*m ∧
      2*state n p (t+1) ≤ m*state n p t+1 := by
  refine ⟨3^(state n p t % 2),?_,?_⟩
  · by_cases a : t<p
    · unfold state A
      rw [ite_eq_left a,init rfl (by omega : t+1≤p),init rfl a.le,oddCount,pow_add]
    · unfold state A ext2
      rw [ite_eq_right (by omega),ite_eq_right a,ite_eq_right a,show t+1-p=t-p+1 by omega,
        oddCount,←add_assoc,pow_add]
  · by_cases a : t+1<p
    · unfold state
      rw [ite_eq_left a,ite_eq_left (by omega),Function.iterate_succ_apply']
      exact step _
    by_cases u : t<p
    · have q := step (T^[t] n)
      specialize endpt (by omega)
      rw [show p=t+1 by omega,Function.iterate_succ_apply'] at endpt
      unfold state
      rw [ite_eq_right a,ite_eq_left u,show t+1-p=0 by omega,Function.iterate_zero_apply]
      omega
    unfold state
    rw [ite_eq_right a,ite_eq_right u,show t+1-p=t-p+1 by omega,Function.iterate_succ_apply']
    exact step _

lemma passage {n B p i j G : ℕ} (hp : 0<p)
    (g : 3^oddCount T n p ≤ 2^p*3^G) (endpt : p≤j → n≤T^[p] n) (b : Cap n p B)
    (r : i ≤ j) (h : j≤2*p) (t : j ≤ i+p) :
    state n p j ≤ 3^(B+G) * (state n p i+(j-i)) := by
  let C := 3^(B+G)
  let K (s : ℕ) := 3^A n p j * 2^s
  let M (s : ℕ) := 3^A n p s * 2^j
  have f (s : ℕ) (l : i ≤ s) (u : s ≤ j) : K s ≤ M s*C :=
    coefficient hp g b u h (by omega)
  have d (s : ℕ) (l : i ≤ s) (u : s ≤ j) :
      K s*state n p s ≤ M s*C*(state n p i+(s-i)) := by
    induction s, l using Nat.le_induction with
    | base =>
      rw [Nat.sub_self,add_zero]
      exact Nat.mul_le_mul_right _ (f _ le_rfl r)
    | succ s le ih =>
      obtain ⟨m,v,e⟩ := advance (n:=n) (p:=p) s (fun _ => endpt (by omega))
      have w : M (s+1)=M s*m := by unfold M;rw [v];ring
      have z : K (s+1)=K s*2 := by unfold K;rw [pow_succ 2,mul_assoc]
      have y : K s ≤ M (s+1)*C := by have := f _ (by omega) u;omega
      rw [z,w,show s+1-i=s-i+1 by omega]
      rw [w] at y
      linarith only [Nat.mul_le_mul_left m (ih (by omega)), Nat.mul_le_mul_left (K s) e,y]
  exact Nat.le_of_mul_le_mul_left (by simpa only [K,M,C,mul_assoc] using d j r le_rfl)
    (show 0 < 3^A n p j*2^j by positivity)

theorem all_small {n B p : ℕ} (hn : 0<n) (hp : 0<p)
    (g : 3^oddCount T n p < 2^p) (endpt : n≤T^[p] n) (b : Cap n p B)
    {j : ℕ} (hj : j<p) : T^[j] n < 3^B * (p^15+p) := by
  obtain ⟨i,hi,_,m⟩ := S0070 n p hn g endpt
  let l := if i ≤ j then j else p+j
  have a : i ≤ l ∧ l ≤ i+p ∧ l≤2*p := by unfold l;split <;>omega
  have w : state n p l=T^[j] n := by
    unfold state l
    split <;> simp
  have u := passage (G:=0) hp (by simpa using g.le) (fun _ => endpt) b a.1 a.2.2 a.2.1
  rw [w,show state n p i=T^[i] n by unfold state;rw [ite_eq_left hi]] at u
  exact u.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))

def level (B p : ℕ) := (8*B+4)/5+15*(p.log2+1)+1

lemma ternary_bits (s : ℕ) : 3^s ≤ 2^((8*s+4)/5) := by
  let k := (8*s+4)/5
  change 3^s ≤ 2^k
  apply (Nat.pow_le_pow_iff_left (by decide : (5:ℕ)≠0)).mp
  rw [←pow_mul 3,mul_comm s,pow_mul 3,←pow_mul 2]
  exact (Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) s).trans
    (by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (by unfold k;omega))

lemma height_bits {B p : ℕ} :
    3^B*(p^15+p) ≤ 2^level B p := by
  let k := (8*B+4)/5
  have h : 3^B ≤ 2^k := ternary_bits B
  have u := Nat.pow_le_pow_left (Nat.lt_log2_self (n:=p)).le 15
  have q : p ≤ p^15 := Nat.le_self_pow (by decide) _
  change _ ≤ 2^(k+15*(p.log2+1)+1)
  rw [pow_succ 2 (k+15*(p.log2+1)),pow_add 2 k,mul_comm 15,pow_mul 2 (p.log2+1) 15,mul_assoc]
  exact Nat.mul_le_mul h (by omega)

lemma one_impossible {n p : ℕ} (hn : 3≤n) (endpt : n≤T^[p] n)
    {i : ℕ} (h : i≤p) (eq : T^[i] n=1) : False := by
  rw [←Nat.sub_add_cancel h,Function.iterate_add_apply,eq] at endpt
  have := iter_one (p-i)
  omega

lemma unbroken {n p i k : ℕ} (hn : 0<n) (avoid : ∀ j, j<p → T^[j] n≠1)
    (s : ∀ j, j<p → T^[j] n<2^k)
    (u : i+2*(k+1)≤p) : ¬Balanced (T^[i] n) (2*(k+1)) := by
  intro h
  have t (j) (hj : j ∈ range (k+2)) :
      j ≤ k+1 ∧ T^[j] (T^[i] n)<2^k := by
    have := mem_range.mp hj
    rw [←Function.iterate_add_apply]
    exact ⟨by omega,s _ (by omega)⟩
  obtain ⟨r,hr,e⟩ := many_small (iter_pos (by omega : 0<n) i) h
    (range (k+2)) (by simp) t
  apply avoid (r+i) (by omega)
  rwa [Function.iterate_add_apply]

namespace Control
variable {n p B i j k : ℕ} {c : ℕ → ℕ} {r : ℚ}

lemma small (b : Control n p B c r) (hn : 0<n) (hp : 0<p)
    (g : 3^oddCount T n p < 2^p) (endpt : n≤T^[p] n)
    (hj : j<p) : T^[j] n < 2^level (B+2) p :=
  (all_small hn hp g endpt b.cap hj).trans_le height_bits

lemma flat (b : Control n p B c r) (v : i+k≤p) (e : c i=c (i+k)) {a l : ℕ}
    (h : a+l≤k) : c (i+a)=c (i+a+l) := by
  have := b.mono (by omega : i ≤ i+a) (by omega)
  have := b.mono (by omega : i+a ≤ i+a+l) (by omega)
  have := b.mono (by omega : i+a+l ≤ i+k) v
  omega

lemma transfer (b : Control n p B c r) (v : i+k≤p) (e : c i=c (i+k)) :
    Balanced (T^[i] n) k := by
  intro a d l ha hd
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply,add_comm a,add_comm d]
  exact b.good _ _ _ (by omega) (by omega) (b.flat v e ha) (b.flat v e hd)

/-- Each disjoint block must spend a unit of the counter. -/
lemma pack {m J : ℕ} (b : Control n p B c r) (bound : J≤p)
    (h : ∀ i, i+m≤J → c i ≠ c (i+m)) : J < (B+1)*m := by
  have f (t : ℕ) (a : t*m≤J) : t ≤ c (t*m) := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      rw [Nat.succ_mul] at a ⊢
      have := ih (by omega)
      have := b.mono (by omega : t*m≤t*m+m) (a.trans bound)
      have := h _ a
      omega
  by_contra! x
  have := f _ x
  have := b.mono (x.trans bound) le_rfl
  have := b.budget
  omega

def marked (c : ℕ → ℕ) (p : ℕ) := (range p).filter (fun i => c i < c (i+1))

lemma charge (b : Control n p B c r) : (marked c p).card ≤ B := by
  have le (i) (hi : i ∈ marked c p) : i<p ∧ c i<c (i+1) :=
    ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have lt (i j) (hi : i ∈ marked c p) (hj : j ∈ marked c p) (l : i < j) : c i < c j :=
    (le i hi).2.trans_le (b.mono l (le j hj).1.le)
  rw [←card_range B]
  apply card_le_card_of_injOn c
  · intro i hi
    have h := le i hi
    exact mem_range.mpr (h.2.trans_le ((b.mono h.1 le_rfl).trans b.budget))
  · intro i hi j hj h
    rcases lt_trichotomy i j with t|t|t
    · exact ((lt i j hi hj t).ne h).elim
    · exact t
    · exact ((lt j i hj hi t).ne h.symm).elim

lemma find_change (b : Control n p B c r) (v : i+k≤p) (h : c i ≠ c (i+k)) :
    ∃ d<k, i+d ∈ marked c p := by
  induction k with
  | zero => simp at h
  | succ k ih =>
    by_cases e : c i=c (i+k)
    · have := b.mono (by omega : i+k ≤ i+(k+1)) v
      exact ⟨k,by omega,mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [add_assoc];omega⟩⟩
    obtain ⟨d,a,t⟩ := ih (by omega) e
    exact ⟨d,by omega,t⟩

/-- Counter bound for any paradoxical segment starting at n ≥ 3.
The segment may run through a cycle more than once. -/
theorem defect_bound (b : Control n p B c r) (hn : 3≤n)
    (g : 3^oddCount T n p < 2^p) (endpt : n≤T^[p] n) :
    p < (B+1) * (2*(level (B+2) p+1)) := by
  have hp : 0<p := by by_contra! h;rw [show p=0 by omega] at g;simp [oddCount] at g
  apply b.pack le_rfl
  intro i u h
  exact unbroken (p:=p) (n:=n) (by omega) (fun _ v => one_impossible hn endpt v.le)
    (fun _ v => b.small (by omega) hp g endpt v) u (b.transfer u h)

/-- On a repetition-free segment compare aligned factors across
different gaps. All the intact factors participate in a single
pigeonhole argument. -/
theorem injective_defect (b : Control n p B c r) (hn : 0<n)
    (g : 3^oddCount T n p < 2^p) (endpt : n≤T^[p] n)
    (inj : ∀ i j : ℕ, i < j → j<p → T^[i] n ≠ T^[j] n) :
    p ≤ level (B+2) p * (B+2) := by
  classical
  have hp : 0<p := by by_contra! h;rw [show p=0 by omega] at g;simp [oddCount] at g
  let k := level (B+2) p
  have kp : 0<k := by unfold k level;omega
  let s := (range (p+1-k)).filter (fun i => c i=c (i+k))
  let bad (d : ℕ) := (marked c p).image (fun t => t-d)
  have ub (i) (hi : i ∈ s) : i+k≤p := by
    have := mem_range.mp (mem_filter.mp hi).1
    omega
  have t : Compatible n k s := by
    intro i hi j hj d L hd
    have x := ub i hi
    have z := ub j hj
    exact b.good _ _ _ (by omega) (by omega) (b.flat x (mem_filter.mp hi).2 hd)
      (b.flat z (mem_filter.mp hj).2 hd)
  have a : s.card ≤ k+1 := by
    by_contra! h
    have u (i) (hi : i ∈ s) : T^[i] n<2^k :=
      b.small hn hp g endpt (by have := ub i hi;omega)
    obtain ⟨i,_,j,hj,l,e⟩ := repeat_small t h u
    exact inj i j l (by have := ub j hj;omega) e
  have v : range (p+1-k) ⊆ s ∪ (range k).biUnion bad := by
    intro i hi
    by_cases f : c i=c (i+k)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,f⟩)
    have := mem_range.mp hi
    obtain ⟨d,hd,h⟩ := b.find_change (by omega : i+k≤p) f
    exact mem_union_right _ (mem_biUnion.mpr ⟨d,mem_range.mpr hd,
      mem_image.mpr ⟨i+d,h,by omega⟩⟩)
  have w : ((range k).biUnion bad).card ≤ k*B := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum (g:=fun _ => B) ?_).trans_eq (by simp)
    intro i _
    exact card_image_le.trans b.charge
  have z := (card_le_card v).trans (card_union_le ..)
  rw [card_range] at z
  change p ≤ k*(B+2)
  rw [mul_add]
  omega

lemma logs (p : ℕ) (hp : 100000 ≤ p) :
    (150*(p.log2+1)+76)^2 ≤ 72*p := by
  by_cases u : p.log2 < 17
  · have a : 150*(p.log2+1)+76 ≤ 2626 := by omega
    exact (Nat.pow_le_pow_left a 2).trans (by omega)
  have aux (k : ℕ) (h : 17≤k) : (150*(k+1)+76)^2 ≤ 72*2^k := by
    induction k, h using Nat.le_induction with
    | base => norm_num
    | succ k le ih =>
      rw [pow_succ 2]
      nlinarith
  exact (aux _ (by omega : 17≤p.log2)).trans
    (Nat.mul_le_mul_left _ (Nat.log2_self_le (n:=p) (by omega)))

/-- A square-root lower bound on the combined cost, with an
explicit constant and no asymptotic threshold left to choose. -/
theorem far (b : Control n p B c r) (hn : 3≤n) (hp : 100000≤p)
    (g : 3^oddCount T n p < 2^p) (endpt : n≤T^[p] n) :
    p < 8*(B+1)^2 := by
  let d := B+1
  let w := 150*(p.log2+1)+76
  have u := b.defect_bound hn g endpt
  have r : 5*(2*(level (B+2) p+1)) ≤ 16*d+w := by
    unfold d w level
    omega
  have a : 5*p < d*(16*d+w) := by
    change p < d*_ at u
    linarith only [u,Nat.mul_le_mul_left d r]
  by_contra! f
  change 8*d^2 ≤ p at f
  have z : (d*w)^2 ≤ (3*p)^2 := by
    have v : w^2 ≤ 72*p := logs p hp
    rw [mul_pow]
    nlinarith only [Nat.mul_le_mul f v]
  have e := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp z
  nlinarith only [f,a,e]

theorem far_injective (b : Control n p B c r) (hn : 0<n) (hp : 100000≤p)
    (g : 3^oddCount T n p < 2^p) (endpt : n≤T^[p] n)
    (inj : ∀ i j : ℕ, i < j → j<p → T^[i] n ≠ T^[j] n) :
    p < 4*(B+2)^2 := by
  let d := B+2
  let w := 150*(p.log2+1)+76
  have u := b.injective_defect hn g endpt inj
  have r : 10*level (B+2) p ≤ 16*d+w := by
    unfold d w level
    omega
  have a : 10*p ≤ d*(16*d+w) := by
    change p ≤ _*d at u
    linarith only [u,Nat.mul_le_mul_left d r]
  by_contra! f
  change 4*d^2 ≤ p at f
  have z : (d*w)^2 ≤ (5*p)^2 := by
    have v : w^2 ≤ 72*p := logs p hp
    rw [mul_pow]
    nlinarith only [Nat.mul_le_mul f v, Nat.zero_le (p^2)]
  have e := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp z
  nlinarith only [f,a,e,hp]

end Control

variable {n y p q d : ℕ} {F : Finset ℕ}

/-! ## Any slope and any endpoint

This bound needs only local balance between consecutive increases of
a counter. Different pieces may even use unrelated slopes. -/
def deadline (L : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 4*deadline L k+10*L+16

lemma deadline_eq (L k : ℕ) :
    3*deadline L k+(10*L+16) = (10*L+16)*4^k := by
  induction k with
  | zero => simp [deadline]
  | succ k ih =>
    rw [deadline,pow_succ,←mul_assoc,←ih]
    omega

lemma state_size {n L : ℕ} (h : n < 4^L) (i : ℕ) :
    T^[i] n < 4^(L+(3*i+9)/10) := by
  have a : 3^i ≤ 2^i*4^((3*i+9)/10) := by
    apply (Nat.pow_le_pow_iff_left (by decide : (10:ℕ)≠0)).mp
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm i,pow_mul,pow_mul]
    have t := Nat.pow_le_pow_left (by decide : 3^10 ≤ 2^10*4^3) i
    rw [mul_pow,←pow_mul 4] at t
    exact t.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  change T^[i] n+1 ≤ _
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^i by positivity)
  exact (growth n i).trans ((Nat.mul_le_mul a (show n+1≤4^L from h)).trans_eq
    (by rw [pow_add];ring))

/-- A uniform logarithmic lower bound on the number of pieces in an
arbitrary decomposition into balanced factors before reaching 1. -/
theorem geometric {n p L B : ℕ} {c : ℕ → ℕ} (hn : 0<n) (h : n < 4^L)
    (mono : ∀ {i j}, i ≤ j → j≤p → c i ≤ c j) (bound : c p≤B)
    (local_bal : ∀ i l, i+l≤p → c i=c (i+l) → Balanced (T^[i] n) l)
    (avoid : ∀ i, i<p → T^[i] n≠1) :
    3*p+(10*L+16) < (10*L+16)*4^(B+1) := by
  have g (k : ℕ) (u : deadline L k≤p) : k≤c (deadline L k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      let i := deadline L k
      let x := L+(3*i+9)/10
      have e : deadline L (k+1)=4*i+10*L+16 := rfl
      have v : i+(10*x+6) ≤ deadline L (k+1) := by unfold x;omega
      have w := ih (show i≤p by omega)
      have z := mono (show i ≤ i+(10*x+6) by omega) (v.trans u)
      have t := mono v u
      change k≤c i at w
      by_contra! a
      have b := local_bal i (10*x+6) (v.trans u) (by omega)
      obtain ⟨j,hj,eq⟩ := effective (iter_pos hn i) (state_size h i) b
      apply avoid (j+i) (by unfold x at *;omega)
      rwa [Function.iterate_add_apply]
  rw [←deadline_eq]
  by_contra! f
  have v : deadline L (B+1)≤p := by omega
  have := g _ v
  have := mono v le_rfl
  omega

/-! ## Arbitrary prefixes with controlled excess odd count -/
def depth (n p B G : ℕ) := (8*(B+2+G)+4)/5+((n+p).log2+1)

lemma initial_small {n p B G j : ℕ} (h : Cap n p (B+2))
    (g : 3^oddCount T n p ≤ 2^p*3^G) (v : j<p) :
    T^[j] n < 2^depth n p B G := by
  have hp : 0<p := by omega
  have a := passage (j:=j) hp g (fun u => (v.not_ge u).elim) h
    (show 0 ≤ j by omega) (by omega) (by omega)
  unfold state at a
  rw [ite_eq_left hp,ite_eq_left v,Function.iterate_zero_apply,Nat.sub_zero] at a
  unfold depth
  rw [pow_add]
  exact a.trans_lt ((Nat.mul_lt_mul_of_pos_left (show n+j < n+p by omega)
    (by positivity)).trans_le (Nat.mul_le_mul (ternary_bits _) Nat.lt_log2_self.le))

lemma alternation (i : ℕ) : 2*oddCount T 1 i+1=i+T^[i] 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [oddCount,Function.iterate_succ_apply']
    rcases iter_one i with h|h <;> rw [h] at ih ⊢
    · rw [show T 1=2 by rfl]
      omega
    · rw [show T 2=1 by rfl]
      omega

namespace Control
variable {n p B G : ℕ} {c : ℕ → ℕ} {r : ℚ}

/-- A tradeoff between edits, initial size and excess odd count.
Only the chosen prefix is used, with no return assumption. -/
theorem before_one (b : Control n p B c r) (hn : 0<n)
    (g : 3^oddCount T n p ≤ 2^p*3^G)
    {J : ℕ} (v : J≤p) (avoid : ∀ i, i<J → T^[i] n≠1) :
    J < (B+1)*(2*(depth n p B G+1)) := by
  apply b.pack v
  intro i u h
  exact unbroken hn avoid (fun _ w => initial_small b.cap g (w.trans_le v)) u
    (b.transfer (u.trans v) h)

theorem density (b : Control n p B c r) {M : ℕ} (cb : B+1 ≤ M) (ce : G ≤ M)
    (a : 2^p ≤ 3^(oddCount T n p+G)) (hp : 48*M≤p) :
    (7:ℚ) ≤ 12*r := by
  have w : 5*p ≤ 8*(oddCount T n p+G) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
    rw [mul_comm 5,pow_mul,pow_mul]
    exact (Nat.pow_le_pow_left a 5).trans (by
      rw [←pow_mul,mul_comm _ 5,pow_mul]
      exact Nat.pow_le_pow_left (by decide : (3:ℕ)^5 ≤ 2^8) _)
  have z : 5*(p:ℚ) ≤ 8*((oddCount T n p:ℚ)+M) := by
    exact_mod_cast (show 5*p ≤ 8*(oddCount T n p+M) by omega)
  have v := (abs_le.mp (b.approx (Nat.zero_le p) le_rfl)).2
  rw [show dev n r 0=0 by simp [dev,oddCount]] at v
  unfold dev at v
  have a' : (c p:ℚ)+1 ≤ M := by exact_mod_cast (show c p+1 ≤ M by have := b.budget;omega)
  have t : (48:ℚ)*M ≤ p := by exact_mod_cast hp
  have u : (0:ℚ) ≤ c 0 := by positivity
  apply le_of_mul_le_mul_left _ (show (0:ℚ)<p by exact_mod_cast (show 0<p by omega))
  linarith only [a',t,u,v,z]

lemma short_tail (b : Control n p B c r) {M : ℕ} (cb : B+1≤M) (hr : 7 ≤ 12*r)
    {i : ℕ} (v : i≤p) (one : T^[i] n=1) : p-i ≤ 12*M+6 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le v
  rw [Nat.add_sub_cancel_left]
  have e : 2*oddCount T 1 l ≤ l+1 := by
    have := alternation l
    have := iter_one l
    omega
  have u := (abs_le.mp (b.approx v le_rfl)).1
  unfold dev at u
  rw [count_diff, count,one] at u
  push_cast at u
  have z : 2*(oddCount T 1 l:ℚ) ≤ (l:ℚ)+1 := by exact_mod_cast e
  have t : (c (i+l):ℚ)+1 ≤ M := by
    exact_mod_cast (show c (i+l)+1 ≤ M by have := b.budget;omega)
  have w : (l:ℚ) ≤ 12*(M:ℚ)+6 := by
    have m : (0:ℚ) ≤ c i := by positivity
    linarith only [u,z,t,m,mul_le_mul_of_nonneg_left hr (show (0:ℚ)≤l by positivity)]
  exact_mod_cast w

lemma log_growth (x : ℕ) (h : n+p≤2*x) :
    (n+p).log2 ≤ x.log2+1 := by
  by_cases e : n+p=0
  · rw [e];exact Nat.zero_le _
  have v := Nat.log2_self_le (n:=n+p) (by omega)
  have z : 2*x < 2^(x.log2+1+1) := by
    rw [pow_succ 2 (x.log2+1),mul_comm 2]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by decide)
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (v.trans_lt (h.trans_lt z))
  omega

lemma log_small (hp : 48≤p) : 3*p.log2^2 ≤ 2*p := by
  by_cases u : p.log2 < 6
  · exact (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega : p.log2≤5) 2)).trans (by omega)
  have aux (k : ℕ) (h : 6≤k) : 3*k^2 ≤ 2*2^k := by
    induction k, h using Nat.le_induction with
    | base => norm_num
    | succ k h ih =>
      rw [pow_succ 2]
      nlinarith
  exact (aux _ (by omega : 6≤p.log2)).trans
    (Nat.mul_le_mul_left _ (Nat.log2_self_le (n:=p) (by omega)))

/-- Uniform bound for prefixes whose total multiplicative ratio is
between 3^(-G) and 3^G. The initial size enters only logarithmically. -/
theorem critical (b : Control n p B c r) (hn : 0<n)
    (g : 3^oddCount T n p ≤ 2^p*3^G) (a : 2^p ≤ 3^(oddCount T n p+G))
    {M : ℕ} (cb : B+1 ≤ M) (ce : G ≤ M) :
    p < 48*M^2+2*M*n.log2 := by
  by_contra! h
  have hm : 1 ≤ M := by omega
  have f : 48*M^2 ≤ p := by omega
  have hm' : M ≤ M^2 := Nat.le_self_pow (by decide) _
  have hr := b.density cb ce a (by omega)
  have e : ∀ i, i < p-(12*M+6) → T^[i] n≠1 := by
    intro i v u
    have := b.short_tail cb hr (by omega : i≤p) u
    omega
  have z := (b.before_one hn g (Nat.sub_le ..) e).trans_le (Nat.mul_le_mul_right _ cb)
  have ub (x : ℕ) (hx : n+p≤2*x) : p < 34*M^2+2*M*x.log2 := by
    have u : 2*(depth n p B G+1) ≤ 10*M+2*x.log2+6 := by
      unfold depth
      have := log_growth x hx
      omega
    have t := z.trans_le (Nat.mul_le_mul_left M u)
    have y : p ≤ (p-(12*M+6))+(12*M+6) := by omega
    linarith only [t,y,hm',hm]
  rcases le_total p n with l|l
  · have := ub n (by omega)
    omega
  have z' : (8*M*p.log2)^2 ≤ p^2 := by
    rw [mul_pow,mul_pow]
    nlinarith only [Nat.mul_le_mul f (log_small (p:=p) (by omega)),Nat.zero_le (p^2)]
  have := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp z'
  linarith only [this,ub p (by omega),f,hm,hm']

end Control

lemma Edit.flip (s : Edit n y p q d) : Edit y n q p d := by
  induction s with
  | nil => exact .nil
  | keep _ e ih => exact ih.keep e.symm
  | change _ ih => exact ih.change
  | left _ ih => exact ih.right
  | right _ ih => exact ih.left

/-- A single edit can distort the multiplicative coefficient by at
most a factor of 3. This compares arbitrary endpoints of a script. -/
lemma Edit.scale (s : Edit n y p q d) :
    3^oddCount T n p*2^q ≤ 3^oddCount T y q*2^p*3^d := by
  have bound (x : ℕ) : 3^(x%2) ≤ 3 :=
    (Nat.pow_le_pow_right (by decide : 0<3) (show x%2≤1 by omega)).trans_eq (by simp)
  have low (x : ℕ) : 1≤3^(x%2) := (show 0<3^(x%2) by positivity)
  induction s with
  | nil => simp [oddCount]
  | @keep i j e _ h ih =>
    rw [oddCount,oddCount,h,pow_add 3,pow_add 3,pow_succ 2 j,pow_succ 2 i]
    linarith only [Nat.mul_le_mul_left (3^(T^[j] y%2)) ih]
  | @change i j e _ ih =>
    rw [oddCount,oddCount,pow_add 3,pow_add 3,pow_succ 2 j,pow_succ 2 i,pow_succ 3 e]
    linarith only [Nat.mul_le_mul ih (bound (T^[i] n)),
      Nat.mul_le_mul_left (3^oddCount T y j*2^i*3^e) (low (T^[j] y))]
  | @left i j e _ ih =>
    rw [oddCount,pow_add 3,pow_succ 2 i,pow_succ 3 e]
    linarith only [Nat.mul_le_mul ih (bound (T^[i] n)),
      Nat.zero_le (3^oddCount T y j*2^i*3^e)]
  | @right i j e _ ih =>
    rw [oddCount,pow_add 3,pow_succ 2 j,pow_succ 3 e]
    linarith only [ih,Nat.mul_le_mul_left (3^oddCount T y j*2^i*3^e) (low (T^[j] y)),
      Nat.zero_le (3^oddCount T y j*2^i*3^e)]

theorem edit_geometric {L : ℕ} (hn : 0<n) (h : n < 4^L)
    (b : Shared y q F) (s : Edit n y p q d) (avoid : ∀ i, i<p → T^[i] n≠1) :
    3*p+(10*L+16) < (10*L+16)*4^(F.card+d+1) := by
  obtain ⟨_,_,w⟩ := combined s b
  exact geometric hn h w.mono w.budget (fun _ _ => w.transfer) avoid

theorem edit_critical {C M : ℕ} (hn : 0<n)
    (b : Shared y q F) (s : Edit n y p q d)
    (high : 3^oddCount T y q ≤ 2^q*3^C) (low : 2^q ≤ 3^(oddCount T y q+C))
    (cb : F.card+d+1 ≤ M) (ce : d+C ≤ M) : p < 48*M^2+2*M*n.log2 := by
  obtain ⟨_,_,h⟩ := combined s b
  refine h.critical hn ?_ ?_ cb ce
  · apply Nat.le_of_mul_le_mul_right _ (show 0<2^q by positivity)
    rw [pow_add]
    linarith only [s.scale,Nat.mul_le_mul_right (2^p*3^d) high]
  · apply Nat.le_of_mul_le_mul_right _ (show 0<2^q by positivity)
    rw [pow_add,pow_add]
    rw [pow_add] at low
    linarith only [Nat.mul_le_mul_right (2^p) low,Nat.mul_le_mul_right (3^C) s.flip.scale]

/-- A lower bound on the total number of edits and cuts. No
minimality of the edit script or of a possible period is needed. -/
theorem far (hn : 3≤n) (hp : 100000≤p)
    (g : 3^oddCount T n p < 2^p) (endpt : n≤T^[p] n)
    (b : Shared y q F) (s : Edit n y p q d) :
    p < 8*(F.card+d+1)^2 := by
  obtain ⟨_,_,h⟩ := combined s b
  exact h.far hn hp g endpt

theorem far_injective (hn : 0<n) (hp : 100000≤p)
    (g : 3^oddCount T n p < 2^p) (endpt : n≤T^[p] n)
    (b : Shared y q F) (s : Edit n y p q d)
    (inj : ∀ i j : ℕ, i < j → j<p → T^[i] n ≠ T^[j] n) :
    p < 4*(F.card+d+2)^2 := by
  obtain ⟨_,_,h⟩ := combined s b
  exact h.far_injective hn hp g endpt inj

lemma no_cuts (b : Balanced y q) : Shared y q ∅ :=
  fun i j l a h _ _ => b i j l a h

/-- Finite balanced targets whose total number of ones is within one
of q log₃ 2, including all critical Sturmian factors. -/
theorem critical_word (hn : 0<n) (b : Balanced y q) (s : Edit n y p q d)
    (high : 3^oddCount T y q ≤ 2^q*3) (low : 2^q ≤ 3^(oddCount T y q+1)) :
    p < 48*(d+1)^2+2*(d+1)*n.log2 :=
  edit_critical hn (no_cuts b) s (by simpa using high) low (by simp) le_rfl

/-- The Levenshtein version. Here q need not be p, and every finite
binary target occurs as a parity word by T002. -/
theorem edit_lower (hn : 3≤n) (hp : 100000≤p)
    (g : 3^oddCount T n p < 2^p) (endpt : n≤T^[p] n)
    (b : Balanced y q) (s : Edit n y p q d) : p < 8*(d+1)^2 := by
  simpa using far hn hp g endpt (no_cuts b) s

def dist (n y p : ℕ) := ((range p).filter (fun i => T^[i] n%2≠T^[i] y%2)).card

lemma substitution (n y p : ℕ) : Edit n y p p (dist n y p) := by
  induction p with
  | zero => simpa [dist] using Edit.nil (n:=n) (y:=y)
  | succ p ih =>
    by_cases e : T^[p] n%2=T^[p] y%2
    · rw [show dist n y (p+1)=dist n y p by simp [dist,range_add_one,filter_insert,e]]
      exact ih.keep e
    · rw [show dist n y (p+1)=dist n y p+1 by simp [dist,range_add_one,filter_insert,e]]
      exact ih.change

theorem hamming_lower (hn : 3≤n) (hp : 100000≤p)
    (g : 3^oddCount T n p < 2^p) (endpt : n≤T^[p] n)
    (b : Balanced y p) : p < 8*(dist n y p+1)^2 :=
  edit_lower hn hp g endpt b (substitution ..)

/-- S0069 on an edit neighbourhood of fragmented balanced words. -/
theorem dip (hn : 0<n)
    (g : 3^oddCount T n p < 2^p) (endpt : n≤T^[p] n)
    (b : Shared y q F) (s : Edit n y p q d) (close : 8*(F.card+d+1)^2 ≤ p) :
    ∃ i, i < p ∧ T^[i] n%2=1 ∧ T^[i] n≤1500000000 := by
  by_cases h : p≤100000
  · exact S0052 n p hn h g endpt
  by_cases u : 3≤n
  · exact (close.not_gt (far u (by omega) g endpt b s)).elim
  rcases show n=1 ∨ n=2 by omega with rfl|rfl
  · exact ⟨0,by omega,rfl,by change 1≤1500000000;omega⟩
  · exact ⟨1,by omega,rfl,by change 1≤1500000000;omega⟩

end Defects

end Collatz.P.S0242Aux

open Collatz Collatz.Loop Collatz.P.S0242Aux in
theorem Collatz.P.S0242 : Collatz.S.S0242 := by
  intro n hn h
  obtain ⟨i,e⟩ := eventual hn h
  apply bounded_of_repeat n i (2+i) (by omega)
  rw [Function.iterate_add_apply,e]
  rfl
