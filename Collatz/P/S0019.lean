import Collatz.S.S0019
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic
namespace Collatz.P.S0019Aux
noncomputable section
instance instNeZeroPowThree (n : ℕ) : NeZero (3 ^ n) := ⟨by positivity⟩
def v2 (n : ℕ) : ℕ := n.factorization 2
def syr (n : ℕ) : ℕ := (3 * n + 1) / 2 ^ v2 (3 * n + 1)
def valVec (n N : ℕ) : Fin n → ℕ := fun i => v2 (3 * syr^[i.1] N + 1)
def psum {n : ℕ} (a : Fin n → ℕ) (k : ℕ) : ℕ :=
  ∑ i : Fin n, if i.1 < k then a i else 0
def ssum {n : ℕ} (a : Fin n → ℕ) (i j : ℕ) : ℕ :=
  ∑ t : Fin n, if i ≤ t.1 ∧ t.1 < j then a t else 0
def offsetQ (n : ℕ) (a : Fin n → ℕ) : ℚ :=
  ∑ m : Fin n, (3 : ℚ) ^ (n - 1 - m.1) * ((2 : ℚ) ^ ssum a m.1 n)⁻¹
def affQ (n : ℕ) (a : Fin n → ℕ) (x : ℚ) : ℚ :=
  (3 : ℚ) ^ n * ((2 : ℚ) ^ psum a n)⁻¹ * x + offsetQ n a
def offsetZMod (n k : ℕ) (a : Fin n → ℕ) : ZMod (3 ^ k) :=
  ∑ m : Fin n, (3 : ZMod (3 ^ k)) ^ (n - 1 - m.1) * ((2 : ZMod (3 ^ k))⁻¹) ^ ssum a m.1 n
def offsetRevZMod (n k : ℕ) (a : Fin n → ℕ) : ZMod (3 ^ k) :=
  ∑ r : Fin n, (3 : ZMod (3 ^ k)) ^ r.1 * ((2 : ZMod (3 ^ k))⁻¹) ^ psum a (r.1 + 1)
def alpha : ℝ := 1001 / 1000
noncomputable def logWin (lo hi : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun n => n % 2 = 1)
def logWeight (S : Finset ℕ) : ℝ := ∑ n ∈ S, ((n : ℝ))⁻¹
open Classical in
def logProb (S : Finset ℕ) (P : ℕ → Prop) : ℝ :=
  (∑ n ∈ S.filter P, ((n : ℝ))⁻¹) / logWeight S
def HasPass (x : ℝ) (N : ℕ) : Prop := ∃ n : ℕ, (syr^[n] N : ℝ) ≤ x
open Classical in
def passTime (x : ℝ) (N : ℕ) : ℕ :=
  if h : HasPass x N then Nat.find h else 0
open Classical in
def passLoc (x : ℝ) (N : ℕ) : ℕ :=
  if h : HasPass x N then syr^[Nat.find h] N else 1
def wG2 (a : ℕ) : ℝ := if a = 0 then 0 else ((2 : ℝ)⁻¹) ^ a
def wG4 (g : ℕ) : ℝ := if g = 0 then 0 else (4 : ℝ)⁻¹ * ((3 : ℝ) / 4) ^ (g - 1)
def wPascal (b : ℕ) : ℝ := if b < 2 then 0 else ((b - 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ b
noncomputable def E_geom2 : ∀ n : ℕ, ((Fin n → ℕ) → ℝ) → ℝ
  | 0, F => F Fin.elim0
  | n + 1, F => ∑' a : ℕ, wG2 a * E_geom2 n (fun v => F (Fin.cons a v))
noncomputable def E_geom2C : ∀ n : ℕ, ((Fin n → ℕ) → ℂ) → ℂ
  | 0, F => F Fin.elim0
  | n + 1, F => ∑' a : ℕ, (wG2 a : ℂ) * E_geom2C n (fun v => F (Fin.cons a v))
noncomputable def E_geom4 : ∀ n : ℕ, ((Fin n → ℕ) → ℝ) → ℝ
  | 0, F => F Fin.elim0
  | n + 1, F => ∑' g : ℕ, wG4 g * E_geom4 n (fun v => F (Fin.cons g v))
noncomputable def E_pascal : ∀ m : ℕ, ((Fin m → ℕ) → ℝ) → ℝ
  | 0, F => F Fin.elim0
  | m + 1, F => ∑' b : ℕ, wPascal b * E_pascal m (fun v => F (Fin.cons b v))
open Classical in
def firstHit {N : ℕ} (s : ℕ) (b : Fin N → ℕ) : ℕ :=
  if h : ∃ r : ℕ, 1 ≤ r ∧ r ≤ N ∧ s < psum b r then Nat.find h else N
noncomputable def syracProb (n : ℕ) (Y : ZMod (3 ^ n)) : ℝ :=
  E_geom2 n (fun a => if offsetRevZMod n n a = Y then 1 else 0)
noncomputable def osc (m n : ℕ) : ℝ :=
  if h : m ≤ n then
    ∑ Y : ZMod (3 ^ n),
      |syracProb n Y - ((3 : ℝ) ^ (n - m))⁻¹ *
        ∑ Y' ∈ Finset.univ.filter (fun Y' : ZMod (3 ^ n) =>
          ZMod.castHom (pow_dvd_pow 3 h) (ZMod (3 ^ m)) Y' =
          ZMod.castHom (pow_dvd_pow 3 h) (ZMod (3 ^ m)) Y),
          syracProb n Y'|
  else 0
noncomputable def syracChar (n : ℕ) (ξ : ZMod (3 ^ n)) : ℂ :=
  E_geom2C n (fun a => ZMod.stdAddChar (-(ξ * offsetRevZMod n n a)))
end
end Collatz.P.S0019Aux
namespace Collatz.P.S0019Aux
noncomputable section
open Real Finset
open Nat (find find_spec mod_lt)
open Fin (tail cases)
local notation "Z"=>ℝ
local notation "U"=>ℕ
local notation "i2"=>((2:ℝ)⁻¹)
local macro "js":term=>`(fun _=>(by split_ifs<;>norm_num))
local macro "bp":term=>`((by positivity))
local macro "bo":term=>`((by omega))
local macro "bl":term=>`((by linarith))
local macro "bn":term=>`((by norm_num))
local macro "bs":term=>`((by split_ifs<;>norm_num))
local macro "I(" p:term ")":term=>`((if $p then (1:ℝ) else 0))
local macro "F(" n:term ")":term=>`(Fin $n->ℕ)
local macro "po":tactic=>`(tactic|positivity)
local macro "om":tactic=>`(tactic|omega)
local macro "li":tactic=>`(tactic|linarith)
local macro "ll" "[" xs:term,* "]":tactic=>`(tactic|linarith [$xs,*])
local macro "nl":tactic=>`(tactic|nlinarith)
local macro "mm" "[" xs:term,* "]":tactic=>`(tactic|nlinarith [$xs,*])
local macro "nm":tactic=>`(tactic|norm_num)
local macro "si":tactic=>`(tactic|split_ifs)
local macro "fs":tactic=>`(tactic|field_simp)
local macro "mc" t:term : tactic=>`(tactic|exact_mod_cast $t)
local macro "J" t:term : tactic=>`(tactic|exact $t)
local macro "rf" t:term : tactic=>`(tactic|refine $t)
local macro "bc" h:ident ":" p:term : tactic=>`(tactic|by_cases $h:ident : $p)
local macro "l" h:ident ":" t:term ":=" v:term : tactic=>`(tactic|have $h:ident : $t := $v)
local macro "l" ":" t:term ":=" v:term : tactic=>`(tactic|have : $t := $v)
local macro "o" h:ident ":=" v:term : tactic=>`(tactic|have $h:ident := $v)
local macro "o" ":=" v:term : tactic=>`(tactic|have := $v)
local notation "A"=>wPascal
local notation "H"=>range
local notation "W"=>psum
local notation "V"=>E_pascal
local notation "eg"=>E_geom2
local notation "lp"=>logProb
local notation "vv"=>valVec
local notation "nc"=>Nat.choose
local notation "fh"=>firstHit
local notation "f1"=>mem_filter.mp
local notation "f2"=>mem_filter.mpr
local notation "g1"=>mem_range.mp
local notation "g2"=>mem_range.mpr
local notation "i1"=>mem_Icc.mp
local notation "u1"=>mem_biUnion.mp
local notation "u2"=>mem_biUnion.mpr
local notation "ml"=>mul_le_mul_of_nonneg_left
local notation "sc"=>sum_congr
local notation "ss"=>sum_le_sum
local notation "sl"=>sum_le_sum_of_subset_of_nonneg
local notation "ib"=>Function.iterate_succ_apply
local notation "op"=>Nat.ordProj_mul_ordCompl_eq_self
local notation "tn"=>tsum_nonneg
local notation "fc"=>Fin.cons
local notation "ft"=>Fin.cons_self_tail
local notation "fe"=>Fin.elim0
local notation "mn"=>mul_nonneg
local notation "an"=>abs_of_nonneg
local notation "ca"=>congrArg
local notation "Sm"=>Summable
local notation "se"=>Subsingleton.elim
local notation "as"=>Nat.add_sub_cancel
local notation "na"=>Real.norm_eq_abs
local notation "md"=>Nat.mul_mod_mul_left
local notation "p1"=>pow_succ'
local notation "i0"=>ite_false
local notation "cf"=>congrFun
local notation "cs"=>Nat.choose_succ_succ
local notation "sr'"=>sum_range_succ'
private def t1_a (w:U->Z):∀n,(F(n)->Z)->Z | 0,F=>F fe | n+1,F=>∑' a,w a*t1_a w n λ v=>F (fc a v)
local notation "Ea"=>t1_a
private structure t1_d (w:U->Z):Prop where
 nn:∀a,0<=w a
 sm:Sm w
 ts:∑' a,w a=1
private lemma t1_g:eg=Ea wG2:=by funext n F;induction n with | zero=>rfl | succ n ih=>simp[E_geom2,t1_a,ih]
private lemma t1_X:E_geom4=Ea wG4:=by funext n F;induction n with | zero=>rfl | succ n ih=>simp[E_geom4,t1_a,ih]
private lemma t1_c:V=Ea A:=by funext n F;induction n with | zero=>rfl | succ n ih=>simp[E_pascal,t1_a,ih]
private lemma t1_e (b:U):0<=A b:=by unfold wPascal;si<;>po
private lemma t1_S {f:U->Z} {S T} (h0:f 0=0) (h1:HasSum (λ n=>f (n+1)) S) (he:S=T):Sm f/\∑' n,f n=T:=let h:=(summable_nat_add_iff 1).mp h1.summable;⟨h,by rw[h.tsum_eq_zero_add,h0,zero_add,h1.tsum_eq,he]⟩
private lemma t1_z {r:Z} (h0:0<=r) (h2:r<2):Sm (λ a=>wG2 a*r^a)/\∑' a,wG2 a*r^a=r/(2-r):=t1_S (by simp[wG2]) (((hasSum_geometric_of_lt_one (r:=r/2) bl bl).mul_left (r/2)).congr_fun λ a=>by simp only[wG2,Nat.succ_ne_zero,i0,p1,div_eq_mul_inv,mul_pow];ring) (by field_simp[(bl:2-r≠0),(bl:1-r/2≠0)])
private lemma t1_Q {r:Z} (h0:0<=r) (h2:r<2):Sm (λ b=>A b*r^b)/\∑' b,A b*r^b=(r/(2-r))^2:=t1_S (by simp[wPascal]) (((hasSum_coe_mul_geometric_of_norm_lt_one (by rw[na,an bl];li : ‖r/2‖<1)).mul_left (r/2)).congr_fun λ b=>by cases b with | zero=>simp[wPascal] | succ m=>simp only[wPascal,show ¬m+1+1<2 by om,i0,as,p1,div_eq_mul_inv,mul_pow];ring) (by field_simp[(bl:2-r≠0),(bl:1-r/2≠0)])
private lemma t1_i:t1_d wG2:=by o h:=t1_z zero_le_one one_lt_two;J ⟨λ a=>by unfold wG2;si<;>po,by simpa using h.1,by simpa using h.2.trans bn⟩
private lemma t1_b:t1_d A:=by o h:=t1_Q zero_le_one one_lt_two;J ⟨t1_e,by simpa using h.1,by simpa using h.2.trans bn⟩
private lemma t1_q {w} (hw:∀a,0<=w a):∀{n} {f:F(n)->Z},(∀a,0<=f a)->0<=Ea w n f | 0,_,hf=>hf fe | _+1,_,hf=>tn λ a=>mn (hw a) (t1_q hw λ _=>hf _)
private lemma t1_t {w}:∀{n} (c:Z) (f:F(n)->Z),Ea w n (λ a=>c*f a)=c*Ea w n f | 0,_,_=>rfl | _+1,c,f=>by simp only[t1_a];simp_rw[t1_t,mul_left_comm (w _) c];rw[tsum_mul_left]
private lemma t1_h {w k} (hk:∀x<k,w x=0):∀{m} {f g:F(m)->Z},(∀b,(∀i,k<=b i)->f b=g b)->Ea w m f=Ea w m g
 | 0,_,_,h=>h fe λ i=>i.elim0
 | _+1,_,_,h=>tsum_congr λ x=>if hx:x<k then by simp[hk x hx] else ca (w x*·) (t1_h hk λ v hv=>h (fc x v) λ i=>cases (by simpa using le_of_not_gt hx) hv i)
private lemma t1_O {w}:∀k (F:F(k)->U->Z),Ea w (k+1) (λ b=>F (λ i=>b i.castSucc) (b (Fin.last k)))=Ea w k λ u=>∑' x,w x*F u x
 | 0,F=>tsum_congr λ x=>ca (w x*·) (ca (λ u=>F u x) (funext λ i=>i.elim0))
 | k+1,F=>tsum_congr λ a=>ca (w a*·) (by rw[<-t1_O k (λ u x=>F (fc a u) x)];congr 1;ext v;J ca (λ u=>F u _) (funext λ⟨i,_⟩=>by cases i<;>rfl))
section
variable {w:U->Z} (hw:t1_d w)
include hw
private lemma t1_F:∀{n} {f:F(n)->Z} {B},0<=B->(∀a,|f a|<=B)->|Ea w n f|<=B
 | 0,_,_,_,hf=>hf fe
 | n+1,f,B,hB,hf=>by simp only[t1_a];l hb:∀a,‖w a*Ea w n λ v=>f (fc a v)‖<=w a*B:=λ a=>(by rw[na,abs_mul,an (hw.nn a)];J ml (t1_F hB λ _=>hf _) (hw.nn a));o s:=hw.sm.mul_right B;o hs:=Summable.of_nonneg_of_le (λ _=>norm_nonneg _) hb s;J ((na _).symm.trans_le (norm_tsum_le_tsum_norm hs)).trans ((hs.tsum_le_tsum hb s).trans_eq (by rw[tsum_mul_right,hw.ts,one_mul]))
private lemma t1_v {n} {f:F(n+1)->Z} (hf:∃B,∀a,|f a|<=B):Sm λ a=>w a*Ea w n λ v=>f (fc a v):=by rcases hf with ⟨B,hB⟩;rf .of_norm_bounded (hw.sm.mul_right B) λ a=>?_;rw[na,abs_mul,an (hw.nn a)];J ml (t1_F hw ((abs_nonneg _).trans (hB λ _=>0)) λ _=>hB _) (hw.nn a)
private lemma t1_j (n) (c:Z):Ea w n (λ _=>c)=c:=by induction n with | zero=>rfl | succ n ih=>simp[t1_a,ih,tsum_mul_right,hw.ts]
private lemma t1_o:∀{n} {f g:F(n)->Z},(∀a,0<=f a)->(∀a,f a<=g a)->(∃B,∀a,g a<=B)->Ea w n f<=Ea w n g | 0,_,_,_,h,_=>h fe | _+1,f,g,hf,h,⟨B,hB⟩=>(t1_v hw ⟨B,λ a=>by rw[an (hf a)];J (h a).trans (hB a)⟩).tsum_le_tsum (λ a=>ml (t1_o (λ _=>hf _) (λ _=>h _) ⟨B,λ _=>hB _⟩) (hw.nn a)) (t1_v hw ⟨B,λ a=>by rw[an ((hf a).trans (h a))];J hB a⟩)
private lemma t1_n:∀{n} {f g:F(n)->Z},(∃B,∀a,|f a|<=B)->(∃B,∀a,|g a|<=B)->Ea w n (λ a=>f a+g a)=Ea w n f+Ea w n g | 0,_,_,_,_=>rfl | _+1,f,g,⟨Bf,hf⟩,⟨Bg,hg⟩=>by simp only[t1_a];simp_rw[t1_n ⟨Bf,λ _=>hf _⟩ ⟨Bg,λ _=>hg _⟩,mul_add];J (t1_v hw ⟨Bf,hf⟩).tsum_add (t1_v hw ⟨Bg,hg⟩)
private lemma t1_s {ι n} (I:Finset ι) (f:ι->F(n)->Z) (hf:∀i∈I,∀a,|f i a|<=1):Ea w n (λ a=>∑i∈I,f i a)=∑i∈I,Ea w n (f i):=by classical induction I using Finset.induction_on with | empty=>simp[t1_j hw] | insert j s hj ih=>o hs:=λ i hi=>hf i (mem_insert_of_mem hi);simp_rw[sum_insert hj];rw[t1_n hw ⟨1,hf j (mem_insert_self j s)⟩ ⟨s.card,λ a=>(abs_sum_le_sum_abs _ _).trans ((ss λ i hi=>hs i hi a).trans_eq (by simp))⟩,ih hs]
private lemma t1_8:∀{k N} (h:k<=N) (F:F(k)->Z),Ea w N (λ b=>F λ i=>b ⟨i.1,bo⟩)=Ea w k F
 | 0,N,_,F=>by rw[show (λ b:F(N)=>F λ i=>b ⟨i.1,bo⟩)=λ _=>F fe by ext b;congr 1;ext i;J i.elim0,t1_j hw];rfl
 | k+1,N,h,F=>by cases N with | zero=>om | succ N'=>rf tsum_congr λ x=>ca (w x*·) ?_;rw[<-t1_8 (k:=k) (N:=N') (Nat.le_of_succ_le_succ h) (λ v=>F (fc x v))];congr 1;ext b;J ca F (funext λ⟨i,_⟩=>by cases i<;>rfl)
end
theorem E_geom2_const (n : ℕ) (c : ℝ) : E_geom2 n (fun _ => c) = c := by rw[t1_g];J t1_j t1_i n c
theorem E_geom2_nonneg {n : ℕ} {f : (Fin n → ℕ) → ℝ} (hf : ∀ a, 0 ≤ f a) : 0 ≤ E_geom2 n f := by rw[t1_g];J t1_q t1_i.nn hf
theorem E_geom2_mono {n : ℕ} {f g : (Fin n → ℕ) → ℝ} (hf : ∀ a, 0 ≤ f a) (hfg : ∀ a, f a ≤ g a) (hg : ∃ B, ∀ a, g a ≤ B) : E_geom2 n f ≤ E_geom2 n g := by rw[t1_g];J t1_o t1_i hf hfg hg
theorem E_geom2_add {n : ℕ} {f g : (Fin n → ℕ) → ℝ} (hf : ∃ B, ∀ a, |f a| ≤ B) (hg : ∃ B, ∀ a, |g a| ≤ B) : E_geom2 n (fun a => f a + g a) = E_geom2 n f + E_geom2 n g := by rw[t1_g];J t1_n t1_i hf hg
theorem E_geom2_smul {n : ℕ} (c : ℝ) (f : (Fin n → ℕ) → ℝ) : E_geom2 n (fun a => c * f a) = c * E_geom2 n f := by rw[t1_g];J t1_t c f
theorem E_pascal_const (m : ℕ) (c : ℝ) : E_pascal m (fun _ => c) = c := by rw[t1_c];J t1_j t1_b m c
theorem E_pascal_nonneg {m : ℕ} {f : (Fin m → ℕ) → ℝ} (hf : ∀ b, 0 ≤ f b) : 0 ≤ E_pascal m f := by rw[t1_c];J t1_q t1_b.nn hf
theorem E_pascal_mono {m : ℕ} {f g : (Fin m → ℕ) → ℝ} (hf : ∀ b, 0 ≤ f b) (hfg : ∀ b, f b ≤ g b) (hg : ∃ B, ∀ b, g b ≤ B) : E_pascal m f ≤ E_pascal m g := by rw[t1_c];J t1_o t1_b hf hfg hg
theorem E_pascal_add {m : ℕ} {f g : (Fin m → ℕ) → ℝ} (hf : ∃ B, ∀ b, |f b| ≤ B) (hg : ∃ B, ∀ b, |g b| ≤ B) : E_pascal m (fun b => f b + g b) = E_pascal m f + E_pascal m g := by rw[t1_c];J t1_n t1_b hf hg
theorem E_pascal_smul {m : ℕ} (c : ℝ) (f : (Fin m → ℕ) → ℝ) : E_pascal m (fun b => c * f b) = c * E_pascal m f := by rw[t1_c];J t1_t c f
local notation "pc"=>E_pascal_const
private lemma t1_p {n} (a:F(n)):W a 0=0:=by simp[psum]
private lemma t1_f {n} (x:U) (v:F(n)) (k:U):W (fc x v) (k+1)=x+W v k:=by simp only[psum,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,Nat.zero_lt_succ,ite_true,Nat.add_lt_add_iff_right]
private lemma t1_y {n} (a:F(n)) {k} (hk:k<n):W a (k+1)=W a k+a ⟨k,hk⟩:=by rw[show a ⟨k,hk⟩=∑i,if i=⟨k,hk⟩ then a i else 0 by simp,psum,psum,<-sum_add_distrib];J sc rfl λ _ _=>by simp only[Fin.ext_iff];si<;>om
private lemma t1_N {k N} (h:k<=N) (a:F(N)) {j} (hj:j<=k):W (λ i:Fin k=>a ⟨i.1,bo⟩) j=W a j:=Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ (λ i hi=>by split_ifs with h1<;>[J (hi ⟨⟨i.1,bo⟩,Fin.ext rfl⟩).elim;rfl]) λ _=>rfl
private lemma t1_w {w} (hw:∀a,0<=w a) {r M:Z} (hr:0<=r) (hm:Sm (λ a=>w a*r^a)/\∑' a,w a*r^a=M):∀{n} {f:F(n)->Z} {C:Z},0<=C->(∀a,0<=f a)->(∀a,f a<=C*r^W a n)->Ea w n f<=C*M^n
 | 0,_,_,_,_,h=>by simpa[t1_a,t1_p] using h fe
 | n+1,f,C,hC,hf,h=>by simp only[t1_a];l hM:0<=M:=hm.2 ▸ tn λ a=>mn (hw a) (pow_nonneg hr a);o s:=hm.1.mul_right (C*M^n);l ha:∀a,w a*Ea w n (λ v=>f (fc a v))<=(w a*r^a)*(C*M^n):=λ a=>(by o hs:=t1_w hw hr hm (bp:0<=C*r^a) (λ _=>hf _) λ v=>(by o h1:=h (fc a v);rw[t1_f,pow_add] at h1;li);ll[ml hs (hw a)]);J ((Summable.of_nonneg_of_le (λ a=>mn (hw a) (t1_q hw λ _=>hf _)) ha s).tsum_le_tsum ha s).trans_eq (by rw[tsum_mul_right,hm.2,p1];ring)
private lemma t1_u {t:Z} (ht:|t|<=1/4):exp t<2/\exp t/(2-exp t)<=exp (2*t+8*t^2):=by
 o a:=abs_le.mp ht;set e:=exp t;o p:=exp_pos t;l h1:(1-t)*e<=1:=(mul_le_mul_of_nonneg_right (by ll[add_one_le_exp (-t)] : 1-t<=exp (-t)) p.le).trans_eq (by rw[<-exp_add];simp);l h2:e<2:=(by mm[p]);rf ⟨h2,(div_le_iff₀ bl).mpr ?_⟩
 l hu:(e-1)^2<=4*t^2:=(by
  o:=add_one_le_exp t;bc h0:0<=t
  . l:e-1<=2*t:=(by nl);nl
  . l:e-1<=0:=(by nl);nl)
 l h3:1<=(1-(e-1)^2)*exp (8*t^2):=(by mm[sq_nonneg t,(by mm[a.1,a.2] : t^2<=1/16)] : 1<=(1-4*t^2)*(1+8*t^2)).trans (mul_le_mul bl (by ll[add_one_le_exp (8*t^2)]) bp (by mm[a.1,a.2]));rw[show 2*t+8*t^2=t+t+8*t^2 by ring,exp_add,exp_add];nl
open Classical in
private lemma t1_E {w} (hw:t1_d w) (k:U) (hk:k=1\/k=2) (hm:∀t,|t|<=1/4->Sm (λ a=>w a*(exp t)^a)/\∑' a,w a*(exp t)^a=(exp t/(2-exp t))^k) {n} (hn:1<=n) {z:Z} (hl:0<=z):
  Ea w n (λ a=>I(z<=|((W a n:U):Z)-(2*k:Z)*n|))<=2*exp (-(1/(32*k):Z)*min (z^2/n) z):=by
 l n0:(0:Z)<n:=(by mc hn);l k0:(0:Z)<k:=(by rcases hk with rfl|rfl<;>nm);set a:=-(1/(32*k):Z);l a0:a<=0:=neg_nonpos.mpr bp;set t:Z:=min (z/(16*k*n)) (1/4);set r:Z:=min (z^2/n) z;let d (v:F(n)):Z:=((W v n:U):Z)-(2*k:Z)*n;l t0:0<=t:=le_min bp bn
 l ho:-t*z+8*k*n*t^2<=a*r:=(by
  dsimp[t,r];bc h:z/(16*(k:Z)*n)<=1/4
  . rw[min_eq_left h,show -(z/(16*(k:Z)*n))*z+8*k*n*(z/(16*k*n))^2=a*(z^2/n) by dsimp[a];fs;ring];J mul_le_mul_of_nonpos_left (min_le_left _ _) a0
  . rw[min_eq_right (le_of_not_ge h)];l h4:4*(k:Z)*n<=z:=(by ll[(lt_div_iff₀ bp).mp (lt_of_not_ge h)]);J (by dsimp[a];rcases hk with rfl|rfl<;>push_cast at h4 ⊢<;>li : -(1/4:Z)*z+8*k*n*(1/4:Z)^2<=a*z).trans (mul_le_mul_of_nonpos_left (min_le_right _ _) a0))
 l hs:∀s:Z,s=1\/s=-1->Ea w n (λ v=>I(z<=s*d v))<=exp (a*r):=λ s hs=>by
  l st:|s*t|<=1/4:=(by rcases hs with rfl|rfl<;>rw[show |_*t|=t by simp[an t0]]<;>J min_le_right _ _);l s2:s^2=1:=(by rcases hs with rfl|rfl<;>nm)
  o h1:=t1_w hw.nn (exp_pos _).le (hm (s*t) st) (f:=λ v=>I(z<=s*d v)) (C:=exp (-t*(2*k*s*n+z))) (exp_pos _).le js λ v=>by
   split_ifs with h
   . rw[<-exp_nat_mul,<-exp_add];J one_le_exp ((mn t0 (sub_nonneg.mpr h)).trans_eq (by dsimp[d];ring))
   . po
  rw[<-pow_mul] at h1;o h2:=(pow_le_pow_left₀ (div_nonneg (exp_pos _).le (by ll[(t1_u st).1])) (t1_u st).2 (k*n)).trans_eq (exp_nat_mul _ (k*n)).symm;J (h1.trans (ml h2 (exp_pos _).le)).trans (by rw[<-exp_add];J exp_le_exp.mpr (by rw[show -t*(2*k*s*n+z)+((k*n:U):Z)*(2*(s*t)+8*(s*t)^2)=-t*z+8*k*n*t^2 by push_cast;rw[mul_pow,s2];ring];J ho))
 o q:=t1_o hw js (λ v=>show I(z<=|d v|)<=I(z<=1*d v)+I(z<=(-1)*d v) by split_ifs with h h1 h2<;>first|(nm;done)|(exfalso;rcases le_abs.mp h with h3|h3<;>li)) ⟨2,js⟩;rw[t1_n hw ⟨1,js⟩ ⟨1,js⟩] at q;ll[hs 1 (Or.inl rfl),hs (-1) (Or.inr rfl)]
open Classical in
theorem geom2_chernoff (n : ℕ) (hn : 1 ≤ n) (lam : ℝ) (hlam : 0 ≤ lam) :
    E_geom2 n (fun a => if lam ≤ |((psum a n : ℕ) : ℝ) - 2 * (n : ℝ)| then 1 else 0)
      ≤ 2 * Real.exp (-(1 / 32 : ℝ) * min (lam ^ 2 / (n : ℝ)) lam) := by
 o h:=t1_E t1_i 1 (Or.inl rfl) (λ t ht=>by simpa using t1_z (exp_pos t).le (t1_u ht).1) hn hlam;rw[t1_g];norm_num at h ⊢;J h
open Classical in
theorem pascal_chernoff (m : ℕ) (hm : 1 ≤ m) (lam : ℝ) (hlam : 0 ≤ lam) :
    E_pascal m (fun b => if lam ≤ |((psum b m : ℕ) : ℝ) - 4 * (m : ℝ)| then 1 else 0)
      ≤ 2 * Real.exp (-(1 / 64 : ℝ) * min (lam ^ 2 / (m : ℝ)) lam) := by
 o h:=t1_E t1_b 2 (Or.inr rfl) (λ t ht=>t1_Q (exp_pos t).le (t1_u ht).1) hm hlam;rw[t1_c];norm_num at h ⊢;J h
theorem geom4_tail (p K : ℕ) :
    E_geom4 p (fun g => if K ≤ psum g p then 1 else 0)
      ≤ ((16 / 17 : ℝ) ^ K) * ((17 / 13 : ℝ) ^ p) := by
 rw[t1_X];rf t1_w (λ g=>by unfold wG4;si<;>po) (r:=17/16) bn (t1_S (by simp[wG4]) (((hasSum_geometric_of_lt_one (r:=51/64) bn bn).mul_left (17/64:Z)).congr_fun λ g=>by simp only[wG4,Nat.succ_ne_zero,i0,as,p1];rw[mul_mul_mul_comm,<-mul_pow];nm) bn) (C:=(16/17:Z)^K) bp js λ g=>?_;split_ifs with h
 . J (by rw[<-mul_pow];nm : (1:Z)=(16/17:Z)^K*(17/16:Z)^K).trans_le (ml (pow_le_pow_right₀ bn h) bp)
 . po
private lemma t1_H:∀n:U,n*n*(n+1)<=8*2^n | 0=>bn | 1=>bn | 2=>bn | 3=>bn | 4=>bn | n+5=>by o:=t1_H (n+4);rw[p1];nl
private lemma t1_Z:∀N:U,(N+2)*(nc N (N/2))^2<=2*4^N
 | 0=>bn | 1=>bn
 | N+2=>by
  set m:=N/2;set d:=(m+1)*(N+1-m);rw[(bo:(N+2)/2=m+1)];o h1:=Nat.add_one_mul_choose_eq (N+1) m;l h2:(N+1)*nc N m=nc (N+1) m*(N+1-m):=(by o h:=Nat.add_one_mul_choose_eq N (N-m);rwa[Nat.choose_symm (bo:m<=N),(bo:N-m+1=N+1-m),Nat.choose_symm (bo:m<=N+1)] at h);l hr:d*nc (N+2) (m+1)=(N+2)*(N+1)*nc N m:=(by rw[show d*nc (N+2) (m+1)=nc (N+2) (m+1)*(m+1)*(N+1-m) by dsimp[d];ring,<-h1,mul_assoc,<-h2];ring)
  l hq:(N+4)*(N+2)*(N+1)^2<=16*d^2:=(by
   rcases (bo:N=2*m\/N=2*m+1) with h|h
   . dsimp[d];rw[h,(bo:2*m+1-m=m+1)];J (Nat.le_add_right _ (4*(m+1)*(3*m+2))).trans_eq (by ring)
   . dsimp[d];rw[h,(bo:2*m+1+1-m=m+2)];J (Nat.le_add_right _ (4*(m+1)^2)).trans_eq (by ring))
  rf Nat.le_of_mul_le_mul_left (c:=d^2) ?_ (by dsimp[d];J Nat.pow_pos (Nat.mul_pos bo bo));rw[mul_left_comm,<-mul_pow,hr];J (by ring : _=((N+4)*(N+2)*(N+1)^2)*((N+2)*(nc N m)^2)).trans_le ((Nat.mul_le_mul_left _ (t1_Z N)).trans ((Nat.mul_le_mul_right _ hq).trans_eq (by rw[p1,p1];ring)))
private lemma t1_P (r:U):∀n,∑j∈H n,nc (n-1-j) r=nc n (r+1) | 0=>by simp | n+1=>by rw[as,sr',Nat.sub_zero,sc rfl λ j _=>ca (nc · r) (bo:n-(j+1)=n-1-j),t1_P r n,cs,add_comm]
private lemma t1_9 (r:U):∀n,∑j∈H n,(j+1)*nc (n-1-j) r=nc (n+1) (r+2) | 0=>by simp[Nat.choose_eq_zero_of_lt (bo:1<r+2)] | n+1=>by rw[as,sr',Nat.sub_zero,zero_add,one_mul,sc rfl λ j _=>by rw[(bo:n-(j+1)=n-1-j),add_mul,one_mul],sum_add_distrib,t1_9 r n,add_assoc,t1_P r n,add_comm (nc n (r+1)),<-cs,add_comm,<-cs]
private lemma t1_G:∀k M,V (k+1) (λ b=>I(W b (k+1)=M))=if M=0 then 0 else ((nc (M-1) (2*k+1):U):Z)*i2^M
 | 0,M=>by simp only[E_pascal];rw[show (λ x=>A x*I(W (fc x fe) 1=M))=λ x=>if x=M then A x else 0 by ext x;simp[t1_f,t1_p],tsum_ite_eq];rcases M with _|_|m<;>simp[wPascal,Nat.choose_one_right]
 | k+1,M=>by
  rw[E_pascal,tsum_eq_sum (s:=H (M+1)) λ x hx=>by o:=mem_range.not.mp hx;simp_rw[t1_f,show ∀v:F(k+1),x+W v (k+1)≠M from λ _=>bo,i0];rw[pc,mul_zero]];l hx:∀x,x<=M->V (k+1) (λ v=>I(W (fc x v) (k+2)=M))=V (k+1) λ v=>I(W v (k+1)=M-x):=λ x h=>ca (V (k+1)) (funext λ v=>by rw[t1_f];congr 1;J propext ⟨λ _=>bo,λ _=>bo⟩);rcases M with _|_|m
  . simp[wPascal]
  . simp[wPascal,sum_range_succ]
  . rw[sr',sr',sum_range_succ,hx (m+1+1) bo,(bo:m+2-(m+1+1)=0),t1_G k 0];simp only[zero_add,show A 0=0 by simp[wPascal],show A 1=0 by simp[wPascal],ite_true,zero_mul,mul_zero,add_zero];trans (∑j∈H m,(((j+1)*nc (m-1-j) (2*k+1):U):Z))*i2^(m+2)
    . rw[sum_mul];rf sc rfl λ j hj=>?_;o:=g1 hj;rw[hx (j+1+1) bo,(bo:m+2-(j+1+1)=m-j),t1_G k (m-j),show A (j+1+1)=((j+1:U):Z)*i2^(j+1+1) by simp[wPascal]];simp only[show m-j≠0 by om,i0,show m-j-1=m-1-j by om,Nat.cast_mul];rw[mul_mul_mul_comm,<-pow_add,(bo:j+1+1+(m-j)=m+2)]
    . simp only[show m+2≠0 by om,i0,show m+2-1=m+1 by om,<-Nat.cast_sum];congr 1;norm_cast;J t1_9 (2*k+1) m
private lemma t1_0 {N s} (hN:s+1<=N) {b:F(N)} (hb:∀i,2<=b i):(1<=fh s b/\fh s b<=N)/\∀y,1<=y->y<=N->(fh s b=y ↔ W b (y-1)<=s/\s<W b y):=by
 l e:∃r,1<=r/\r<=N/\s<W b r:=⟨s+1,bo,hN,by l h:∀k,k<=N->2*k<=W b k:=λ k=>(by induction k with | zero=>simp[psum] | succ k ih=>intro _;rw[t1_y b bo];o:=hb ⟨k,bo⟩;o:=ih bo;om);o:=h (s+1) hN;om⟩;simp only[firstHit,e,↓reduceDIte];rf ⟨⟨(find_spec e).1,(find_spec e).2.1⟩,λ y y1 y2=>⟨λ h=>?_,λ⟨hl,hg⟩=>?_⟩⟩
 . o p:=find_spec e;rw[h] at p;rf ⟨?_,p.2.2⟩;bc h1:y=1
   . subst h1;simp[psum]
   . by_contra g;J Nat.find_min e (bo:y-1<find e) ⟨bo,bo,bo⟩
 . o:=Nat.find_min' e ⟨y1,y2,hg⟩;l:y<=find e:=(by by_contra g;l:W b (find e)<=W b (y-1):=ss λ _ _=>(by si<;>om);o:=(find_spec e).2.2;om);om
private lemma t1_6 {P:U->Prop} [DecidablePred P] {r:U} (h:∀x,P x->r<x):∑' x,A x*I(P x)<=((r+1:U):Z)/2^r:=by
 l T:∀n,r<=n->∑b∈Icc (r+1) n,((b-1:U):Z)/2^b=((r+1:U):Z)/2^r-((n+1:U):Z)/2^n:=λ n hn=>(by induction n,hn using Nat.le_induction with | base=>simp | succ k hk ih=>rw[sum_Icc_succ_top bo,ih,as,pow_succ];push_cast;fs;ring);rf Real.tsum_le_of_sum_range_le (λ x=>mn (t1_e x) bs) λ B=>?_;simp_rw[mul_ite,mul_one,mul_zero];rw[<-sum_filter]
 o q:=(sl (by intro x hx;J mem_Icc.mpr ⟨by o:=h x (f1 hx).2;om,by o:=g1 (f1 hx).1;om⟩ : (H B).filter P ⊆ Icc (r+1) B) λ _ _ _=>t1_e _).trans (ss λ x _=>show A x<=((x-1:U):Z)/2^x by unfold wPascal;si<;>[po;rw[div_eq_mul_inv,inv_pow]]);bc c:r<=B
 . J q.trans (by rw[T B c];ll[(bp:(0:Z)<=((B+1:U):Z)/2^B)])
 . J q.trans (by rw[Icc_eq_empty bo,sum_empty];po)
private lemma t1_M (s:U) (f:U->Z):∑L∈H (s+1),f (s-L)=∑r∈H (s+1),f r:=sum_bij (λ L _=>s-L) (λ L h=>g2 (by o:=g1 h;om)) (λ _ h1 _ h2 _=>by o:=g1 h1;o:=g1 h2;om) (λ r h=>⟨s-r,g2 (by o:=g1 h;om),by o:=g1 h;om⟩) λ _ _=>rfl
private lemma t1_D (n:U):∑r∈H (n+1),((r+1:U):Z)/2^r<=4:=by l h:∀k,∑r∈H (k+1),((r+1:U):Z)/2^r=4-((k+3:U):Z)/2^k:=λ k=>(by induction k with | zero=>nm | succ k ih=>rw[sum_range_succ,ih,pow_succ];push_cast;fs;ring);rw[h n];ll[(bp:(0:Z)<=((n+3:U):Z)/2^n)]
private lemma t1_I {N s y} (hN:s+1<=N) (y1:1<=y) (y2:y<=N) (P:U->Prop) [DecidablePred P]:V N (λ b=>I(fh s b=y/\P (W b y)))=∑L∈H (s+1),V (y-1) (λ u=>I(W u (y-1)=L))*∑' x,A x*I(s<L+x/\P (L+x)):=by
 obtain ⟨k,rfl⟩:∃k,y=k+1:=⟨y-1,bo⟩;simp only[as,t1_c];let Q L x:=L<=s/\s<L+x/\P (L+x);let f {m} (hm:k+1<=m) (b:F(m)):Z:=I(Q (W b k) (b ⟨k,bo⟩));let g L:=∑' x,A x*I(s<L+x/\P (L+x))
 rw[t1_h (k:=2) (λ x hx=>by simp[wPascal,hx]) (g:=f y2) λ b hb=>by simp only[(t1_0 hN hb).2 (k+1) y1 y2,as,t1_y b (k:=k) bo,f,Q,and_assoc],show Ea A N (f y2)=Ea A (k+1) (f le_rfl) by rw[<-t1_8 t1_b y2 (f le_rfl)];congr 1;ext b;simp only[f,t1_N y2 b (j:=k) bo],show Ea A (k+1) (f le_rfl)=Ea A k λ u=>∑' x,A x*I(Q (W u k) x) by rw[<-t1_O (w:=A) k λ u x=>I(Q (W u k) x)];congr 1;ext b;simp only[f,Fin.last];rw[show W (λ i:Fin k=>b i.castSucc) k=W b k from t1_N (Nat.le_succ k) b le_rfl],show (λ u:F(k)=>∑' x,A x*I(Q (W u k) x))=λ u=>∑L∈H (s+1),g L*I(W u k=L) by
  ext u;bc c:W u k<=s
  . rw[sum_eq_single (W u k) (λ _ _ h=>by simp[h.symm]) (λ h=>absurd (g2 bo) h)];simp[Q,c,g]
  . rw[sum_eq_zero λ L hL=>by o:=g1 hL;simp[show W u k≠L by om]];simp[Q,c],
  t1_s t1_b _ _ λ L _ u=>by rw[abs_mul];si<;>[simpa[t1_a,g] using t1_F t1_b zero_le_one (f:=λ v:F(1)=>I(s<L+v 0/\P (L+v 0))) js;simp]];J sc rfl λ L _=>by rw[t1_t,mul_comm];rfl
theorem pascal_overshoot (N s Y : ℕ) (hN : s + 1 ≤ N) :
    E_pascal N (fun b => if s + Y ≤ psum b (firstHit s b) then 1 else 0)
      ≤ 16 * ((Y : ℝ) + 2) * ((2 : ℝ) ^ Y)⁻¹ := by
 bc y0:Y=0
 . subst y0;rf (E_pascal_mono js js ⟨1,λ _=>le_rfl⟩).trans (by rw[pc];nm)
 .
  let p y L:=V (y-1) λ u=>I(W u (y-1)=L);set v:=((2:Z)^Y)⁻¹;l sp:V N (λ b=>I(s+Y<=W b (fh s b)))=∑L∈H (s+1),(∑y∈Icc 1 N,p y L)*∑' x,A x*I(s<L+x/\s+Y<=L+x):=(by
   rw[t1_c,t1_h (k:=2) (λ x hx=>by simp[wPascal,hx]) (g:=λ b=>∑y∈Icc 1 N,I(fh s b=y/\s+Y<=W b y)) λ b hb=>by o h:=(t1_0 hN hb).1;rw[sum_eq_single (fh s b) (λ _ _ h=>by simp[h.symm]) (λ hn=>absurd (mem_Icc.mpr h) hn)];simp,t1_s t1_b _ _ λ _ _ _=>bs];trans ∑y∈Icc 1 N,∑L∈H (s+1),p y L*∑' x,A x*I(s<L+x/\s+Y<=L+x)
   . J sc rfl λ y hy=>by rw[<-t1_c];J t1_I hN (i1 hy).1 (i1 hy).2 (λ t=>s+Y<=t)
   . rw[sum_comm];J sc rfl λ _ _=>(sum_mul _ _ _).symm)
  l v0:∀L∈H (s+1),∑y∈Icc 1 N,p y L<=1:=λ L _=>by
   rw[sc rfl λ y hy=>show p y L=Ea A N λ b=>I(W b (y-1)=L) by o:=(i1 hy).2;dsimp[p];rw[t1_c,<-t1_8 t1_b (k:=y-1) (N:=N) bo λ u=>I(W u (y-1)=L)];congr 1;ext b;simp only[t1_N bo b (j:=y-1) le_rfl],<-t1_s t1_b _ _ λ _ _ _=>bs,t1_h (k:=2) (λ x hx=>by simp[wPascal,hx]) (g:=λ b=>min (∑y∈Icc 1 N,I(W b (y-1)=L)) 1) λ b hb=>by l st:∀{a c},a<c->c<=N->W b a<W b c:=λ{a c} h1 h2=>sum_lt_sum (λ _ _=>by si<;>om) ⟨⟨a,bo⟩,mem_univ _,by o:=hb ⟨a,bo⟩;dsimp;si<;>om⟩;rw[min_eq_left (by
    rw[sum_boole];mc Finset.card_le_one.mpr λ a h1 c h2=>by
     o:=i1 (f1 h1).1;o:=i1 (f1 h2).1;o:=(f1 h1).2;o:=(f1 h2).2;rcases lt_trichotomy a c with _|h|_
     . o:=st (a:=a-1) (c:=c-1) bo bo;om
     . J h
     . o:=st (a:=c-1) (c:=a-1) bo bo;om)]]
   J (t1_o t1_b (λ _=>le_min (sum_nonneg λ _ _=>bs) bn) (λ _=>min_le_right _ _) ⟨1,λ _=>le_rfl⟩).trans_eq (t1_j t1_b N 1)
  rw[sp]
  calc _<=∑L∈H (s+1),((s-L+Y:U):Z)/2^(s-L+Y-1):=ss λ L hL=>(mul_le_of_le_one_left (tn λ x=>mn (t1_e x) bs) (v0 L hL)).trans (by o:=g1 hL;simpa[show s-L+Y-1+1=s-L+Y by om] using t1_6 (P:=λ x=>s<L+x/\s+Y<=L+x) (r:=s-L+Y-1) λ x hx=>bo)
   _=∑r∈H (s+1),((r+Y:U):Z)/2^(r+Y-1):=t1_M s λ r=>((r+Y:U):Z)/2^(r+Y-1)
   _<=2*(Y+2)*v*∑r∈H (s+1),((r+1:U):Z)/2^r:=by rw[mul_sum];rf ss λ r _=>?_;rw[show 2*((Y:Z)+2)*v*(((r+1:U):Z)/2^r)=((Y+2)*(r+1))/2^(r+Y-1) by dsimp[v];rw[show (2:Z)^Y=2*2^(Y-1) by rw[<-p1,(bo:Y-1+1=Y)],show (2:Z)^(r+Y-1)=2^r*2^(Y-1) by rw[<-pow_add,(bo:r+(Y-1)=r+Y-1)]];fs;push_cast;ring];J div_le_div_of_nonneg_right (by push_cast;nl) bp
   _<=2*(Y+2)*v*4:=ml (t1_D s) bp
   _<=16*(Y+2)*v:=by ll[(bp:(0:Z)<=(Y+2)*v)]
theorem pascal_anticonc (N s y : ℕ) (hN : s + 1 ≤ N) :
    E_pascal N (fun b => if firstHit s b = y then 1 else 0)
      ≤ 20 / Real.sqrt ((1 + s : ℕ) : ℝ) := by
 set q:=sqrt ((1+s:U):Z);l q0:0<q:=sqrt_pos.mpr bp;l q2:q^2=((1+s:U):Z):=sq_sqrt bp;bc s0:s<400
 . rf (E_pascal_mono js js ⟨1,λ _=>le_rfl⟩).trans ((le_div_iff₀ q0).mpr (by rw[pc,one_mul];J (sqrt_le_left bn).mpr (by mc (bo:1+s<=400))))
 .
  set m:=s/2;bc y0:1<=y/\y<=N
  .
   o m0:=t1_I hN y0.1 y0.2 λ _=>True;simp only[and_true] at m0;rw[m0,<-sum_range_add_sum_Ico _ (bo:m<=s+1)];let p L:=V (y-1) λ u=>I(W u (y-1)=L);let t L:=∑' x,A x*I(s<L+x)
   l q1:∑L∈H m,p L*t L<=8/q:=(by l h1:∑L∈H m,p L*t L<=(m:Z)*(((m+1:U):Z)/2^m):=(ss λ L hL=>(mul_le_of_le_one_left (tn λ x=>mn (t1_e x) bs) ((E_pascal_mono js js ⟨1,λ _=>le_rfl⟩).trans_eq (pc _ 1))).trans (t1_6 (P:=λ x=>s<L+x) (r:=m) λ x hx=>by o:=g1 hL;om)).trans_eq (by simp[sum_const,nsmul_eq_mul]);l ql:(m:Z)*(m:Z)*((m+1:U):Z)<=8*2^m:=(by mc t1_H m);l qn:q<=(m:Z):=le_of_sq_le_sq (by rw[q2];mc (by o:=(bo:200<=m);o:=(bo:1+s<=2*m+2);nl : 1+s<=m^2)) bp;J h1.trans ((show (m:Z)*(((m+1:U):Z)/2^m)<=8/(m:Z) by rw[<-mul_div_assoc,div_le_div_iff₀ bp (by mc (bo:0<m))];li).trans (div_le_div_of_nonneg_left bn q0 qn)))
   l q3:∑L∈Ico m (s+1),p L*t L<=8/q:=(by
    l pm:∀L∈Ico m (s+1),p L<=2/q:=λ L hL=>(by
     o:=(mem_Ico.mp hL).1;bc y1:y=1
     . subst y1;simp only[p,Nat.sub_self,t1_p,show (0:U)≠L by om,i0];po
     . l he:p L=((nc (L-1) (2*(y-2)+1):U):Z)*i2^L:=(by dsimp only[p];rw[show y-1=y-2+1 by om];simpa[show L≠0 by om] using t1_G (y-2) L);rf le_of_sq_le_sq ?_ bp;rw[div_pow,q2,le_div_iff₀ bp];l:((1+s:U):Z)<=4*L:=(by mc (bo:1+s<=4*L));l ch:(L:Z)*((nc (L-1) (2*(y-2)+1):U):Z)^2<=4^L:=(by mc ((Nat.mul_le_mul bo (Nat.pow_le_pow_left (Nat.choose_le_middle _ _) 2)).trans ((t1_Z (L-1)).trans (by rw[show 4^L=4*4^(L-1) by rw[<-p1,(bo:L-1+1=L)]];om))));l:(L:Z)*(p L)^2<=1:=(by rw[he,mul_pow,<-pow_mul,inv_pow,show (2:Z)^(L*2)=4^L by rw[mul_comm,pow_mul];nm,<-mul_assoc];J (mul_le_mul_of_nonneg_right ch bp).trans_eq (mul_inv_cancel₀ bp));mm[sq_nonneg (p L)])
    calc _<=(2/q)*∑L∈Ico m (s+1),((s-L+1:U):Z)/2^(s-L):=by rw[mul_sum];J ss λ L hL=>mul_le_mul (pm L hL) (t1_6 (P:=λ x=>s<L+x) (r:=s-L) λ x hx=>by o:=(mem_Ico.mp hL).2;om) (tn λ x=>mn (t1_e x) bs) bp
     _<=(2/q)*∑L∈H (s+1),((s-L+1:U):Z)/2^(s-L):=by gcongr;intro L hL;J g2 (mem_Ico.mp hL).2
     _<=8/q:=by rw[t1_M s λ r=>((r+1:U):Z)/2^r];J (ml (t1_D s) bp).trans_eq (by ring))
   dsimp[p,t] at q1 q3;rw[div_eq_mul_inv] at q1 q3 ⊢;ll[inv_pos.mpr q0]
  . rw[t1_c,t1_h (k:=2) (λ x hx=>by simp[wPascal,hx]) (g:=λ _=>0) λ b hb=>by simp[show fh s b≠y by o:=(t1_0 hN hb).1;om],t1_j t1_b];po
private lemma t1_1 (N:U):syr N % 2=1:=by l:¬2 ∣ syr N:=Nat.not_dvd_ordCompl Nat.prime_two bo;om
private lemma t1_A {N} (ho:N % 2=1):∀k,(syr^[k] N) % 2=1 | 0=>ho | k+1=>by rw[Function.iterate_succ_apply'];J t1_1 _
private lemma t1_L {a m X s} (ha:a<m) (hs:s % 2=1) (hm:3*X+1 ≡ 2^a*s [MOD 2^m]):v2 (3*X+1)=a/\syr X ≡ s [MOD 2^(m-a)]:=by l p:∀k,2^k ∣ 3*X+1 ↔ k<=(3*X+1).factorization 2:=λ _=>Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two bo;l hv:v2 (3*X+1)=a:=(by o:=(p a).mp ((hm.dvd_iff (pow_dvd_pow 2 bo)).mpr (dvd_mul_right _ _));o:=(p (a+1)).not.mp λ h=>(by o h1:=(hm.dvd_iff (pow_dvd_pow 2 bo)).mp h;rw[pow_succ,mul_dvd_mul_iff_left bp] at h1;om);change (3*X+1).factorization 2=a;om);rf ⟨hv,?_⟩;l hf:2^a*syr X=3*X+1:=(by rw[<-hv];J op _ 2);change (3*X+1) % 2^m=(2^a*s) % 2^m at hm;rw[<-hf,show 2^m=2^a*2^(m-a) by rw[<-pow_add,Nat.add_sub_of_le bo],md,md] at hm;J mul_left_cancel₀ (bp:2^a≠0) hm
private lemma t1_m:∀{n m} {a:F(n)},W a n<m->∀{X Y},X ≡ Y [MOD 2^m]->vv n X=a->vv n Y=a | 0,_,_,_,_,_,_,_=>se _ _ | n+1,m,a,lt,X,Y,xy,hX=>by l c0:W a (n+1)=a 0+W (tail a) n:=(by rw[<-t1_f,ft]);l hf:3*X+1=2^a 0*syr X:=(by rw[<-(cf hX 0 : v2 (3*X+1)=a 0)];J (op _ 2).symm);o s0:=t1_L (bo:a 0<m) (t1_1 X) ((xy.symm.mul_left 3|>.add_right 1).trans (by rw[hf]));o t0:=t1_m bo s0.2.symm (funext λ i=>by simpa[valVec,ib,tail] using cf hX i.succ : vv n (syr X)=tail a);ext i;J cases s0.1 (λ j=>by simpa[valVec,ib,tail] using cf t0 j) i
private lemma t1_3:∀{n m} {a:F(n)},(∀i,1<=a i)->W a n<m->((H (2^m)).filter λ r=>r % 2=1/\vv n r=a).card=2^(m-1-W a n)
 | 0,m,a,_,lt=>by rw[t1_p,Nat.sub_zero];l:2^m=2*2^(m-1):=(by rw[<-p1,(bo:m-1+1=m)]);rw[show (H (2^m)).filter (λ r=>r % 2=1/\vv 0 r=a)=(H (2^(m-1))).image (2*·+1) by ext r;simp only[mem_filter,mem_range,mem_image,se (vv 0 r) a,and_true];J ⟨λ⟨_,_⟩=>⟨r/2,bo,bo⟩,λ⟨_,_,_⟩=>bo⟩,card_image_of_injective _ (λ _ _ h=>bo),card_range]
 | n+1,m,a,ha,lt=>by
  set a0:=a 0;set a':=tail a;set k:=m-a0;set q:=2^m;l c0:W a (n+1)=a0+W a' n:=(by rw[<-t1_f,ft]);l a3:1<=a0:=ha 0;l cp:Nat.Coprime 3 q:=(by decide : Nat.Coprime 3 2).pow_right m;rw[show m-1-W a (n+1)=k-1-W a' n by om,<-t1_3 (n:=n) (m:=k) (a:=a') (λ i=>ha i.succ) bo];rf card_bij (λ r _=>syr r % 2^k) (λ r hr=>?_) (λ r1 h1 r2 h2 eq=>?_) (λ s hs=>?_)
  . rcases f1 hr with ⟨_,_,hv⟩;J f2 ⟨g2 (mod_lt _ bp),by rw[Nat.mod_mod_of_dvd _ (dvd_pow_self 2 bo)];J t1_1 r,t1_m bo (Nat.mod_modEq _ _).symm (funext λ i=>by simpa[valVec,ib,a',tail] using cf hv i.succ)⟩
  . rcases f1 h1 with ⟨b1,_,w1⟩;rcases f1 h2 with ⟨b2,_,w2⟩;l f:∀r,vv (n+1) r=a->2^a0*syr r=3*r+1:=λ r hv=>(by l v0:v2 (3*r+1)=a0:=cf hv 0;rw[<-v0];J op _ 2);l hm:3*r1+1 ≡ 3*r2+1 [MOD q]:=(by change (3*r1+1) % q=(3*r2+1) % q;rw[<-f r1 w1,<-f r2 w2,show q=2^a0*2^k by rw[<-pow_add,Nat.add_sub_of_le bo],md,md,eq]);o rm:=(hm.add_right_cancel' 1).cancel_left_of_coprime cp.symm;rwa[Nat.ModEq,Nat.mod_eq_of_lt (g1 b1),Nat.mod_eq_of_lt (g1 b2)] at rm
  . rcases f1 hs with ⟨s0,s1,s2⟩;l:NeZero q:=⟨bp⟩;set z:ZMod q:=(3:ZMod q)⁻¹*(((2^a0*s:U):ZMod q)-1);set r:=z.val;l h3:(3:ZMod q)*3⁻¹=1:=(by simpa using ZMod.coe_mul_inv_eq_one 3 cp);l hm:3*r+1 ≡ 2^a0*s [MOD q]:=(ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast;simp only[r,ZMod.natCast_zmod_val,z];rw[<-mul_assoc,h3,one_mul,sub_add_cancel];push_cast;rfl);o s3:=t1_L (bo:a0<m) s1 hm;l ro:r % 2=1:=(by o:=(hm.dvd_iff (dvd_pow_self 2 bo)).mpr (dvd_mul_of_dvd_left (dvd_pow_self 2 bo) s);om);o tl:=t1_m bo s3.2.symm s2;J ⟨r,f2 ⟨g2 z.val_lt,ro,by ext i;J cases s3.1 (λ j=>by simpa[valVec,ib,a',tail] using cf tl j) i⟩,Eq.trans s3.2 (Nat.mod_eq_of_lt (g1 s0))⟩
private lemma t1_R {n} (a0:F(n)) (ha0:∀i,1<=a0 i):eg n (λ a=>I(a=a0))=i2^W a0 n:=by
 induction n with | zero=>simp[E_geom2,psum,se fe a0] | succ n ih=>
  conv_lhs => rw[<-ft a0]
  simp only[E_geom2,Fin.cons_inj];rw[tsum_eq_single (a0 0) λ x hx=>by simp[hx,E_geom2_const]];simp only[true_and];rw[ih (tail a0) λ i=>ha0 i.succ];simp only[wG2,show a0 0≠0 by o:=ha0 0;om,i0,<-pow_add];congr 1;rw[<-t1_f,ft]
open Classical in
private lemma t1_l {S:Finset U} {P Q:U->Prop} (h:∀N∈S,P N->Q N):lp S P<=lp S Q:=div_le_div_of_nonneg_right (sl (λ N hN=>f2 ⟨(f1 hN).1,h N (f1 hN).1 (f1 hN).2⟩) λ _ _ _=>bp) (sum_nonneg λ _ _=>bp)
open Classical in
theorem prop_1_10 (n : ℕ) (S : Finset ℕ) (hS : S.Nonempty)
    (hodd : ∀ N ∈ S, N % 2 = 1)
    (C0 : ℝ) (hC0 : 0 ≤ C0)
    (hunif : ∑ r ∈ (Finset.range (2 ^ (3 * n))).filter (· % 2 = 1),
        |logProb S (fun N => N % 2 ^ (3 * n) = r) - ((2 : ℝ) ^ (3 * n - 1))⁻¹|
      ≤ C0 * ((2 : ℝ) ^ (3 * n))⁻¹) :
    ∀ E : (Fin n → ℕ) → Prop,
      |logProb S (fun N => E (valVec n N)) - E_geom2 n (fun a => if E a then 1 else 0)|
        ≤ (3 * C0 + 6) * ((27 / 32 : ℝ) ^ n) := by
 intro E;l w0:0<logWeight S:=let ⟨m,hm⟩:=hS;sum_pos' (λ _ _=>bp) ⟨m,hm,by o:=hodd m hm;l:0<m:=bo;po⟩;bc n0:n=0
 . subst n0;bc h:E fe<;>simp[logProb,h,show ∀N,vv 0 N=fe from λ _=>se _ _,E_geom2,show (∑n∈S,((n:Z))⁻¹)/logWeight S=1 from div_self w0.ne']<;>po
 .
  set k:=3*n;set M:=2^k;set O:=(H M).filter (· % 2=1);set u:Z:=((2:Z)^(k-1))⁻¹;set G:=(Fintype.piFinset λ _:Fin n=>Icc 1 k).filter λ a=>W a n<k;let R (a:F(n)):=O.filter λ r=>vv n r=a
  l g3:∀a∈G,∀i,1<=a i:=λ a h i=>(i1 ((Fintype.mem_piFinset.mp (f1 h).1) i)).1;l g4:∀{a:F(n)},(∀i,1<=a i)->W a n<k->a∈G:=λ{a} h hl=>(by simp only[G,mem_filter,Fintype.mem_piFinset,mem_Icc];J ⟨λ i=>⟨h i,by o h1:=single_le_sum (f:=a) (λ _ _=>Nat.zero_le _) (mem_univ i);rw[show ∑i:Fin n,a i=W a n by simp[psum,Fin.is_lt]] at h1;om⟩,hl⟩)
  l o0:∀{N},N % 2=1->N % M∈O:=λ{N} h=>f2 ⟨g2 (mod_lt _ bp),by rw[Nat.mod_mod_of_dvd _ (dvd_pow_self 2 bo)];J h⟩;l r3:∀a∈G,∀{N},N % 2=1->(vv n N=a ↔ N % M∈R a):=λ a ha {N} h=>(by simp only[R,mem_filter,o0 h,true_and];J ⟨t1_m (f1 ha).2 (Nat.mod_modEq N M).symm,t1_m (f1 ha).2 (Nat.mod_modEq N M)⟩)
  l d0:Set.PairwiseDisjoint (↑G:Set F(n)) R:=λ _ _ _ _ h=>disjoint_left.mpr λ _ h1 h2=>h ((f1 h1).2.symm.trans (f1 h2).2);l bS:∀Q:Finset F(n),Q.biUnion R ⊆ O:=λ _=>biUnion_subset.mpr λ _ _=>filter_subset _ _
  l s0:∀a∈G,((R a).card:Z)*u=i2^W a n:=λ a h=>(by l c:(R a).card=2^(k-1-W a n):=(by rw[show R a=(H M).filter λ r=>r % 2=1/\vv n r=a by ext r;simp[R,O,and_assoc]];J t1_3 (g3 a h) (f1 h).2);rw[c,Nat.cast_pow,Nat.cast_ofNat,inv_pow];dsimp[u];rw[mul_inv_eq_iff_eq_mul₀ bp,eq_comm,inv_mul_eq_iff_eq_mul₀ bp,<-pow_add,(by o:=(f1 h).2;om : W a n+(k-1-W a n)=k-1)])
  l hT:∀T ⊆ O,|lp S (λ N=>N % M∈T)-(T.card:Z)*u|<=C0*((2:Z)^k)⁻¹:=λ T h=>(by rw[show lp S (λ N=>N % M∈T)=∑r∈T,lp S (λ N=>N % M=r) by unfold logProb;rw[<-sum_div];congr 1;rw[<-sum_biUnion λ _ _ _ _ h=>disjoint_left.mpr λ _ h1 h2=>by simp only[mem_filter] at h1 h2;J h (h1.2.symm.trans h2.2)];congr 1;ext N;simp[and_comm],<-nsmul_eq_mul,<-sum_const,<-sum_sub_distrib];J (abs_sum_le_sum_abs _ _).trans ((sl h λ _ _ _=>abs_nonneg _).trans hunif))
  l e0:∀Q:F(n)->Prop,eg n (λ a=>I(Q a/\W a n<k))=(((G.filter Q).biUnion R).card:Z)*u:=λ Q=>by rw[t1_g,t1_h (k:=1) (λ x h=>by simp[Nat.lt_one_iff.mp h,wG2]) (g:=λ a=>∑b∈G.filter Q,I(a=b)) λ a h=>by
    bc c:Q a/\W a n<k
    . rw[sum_eq_single a (λ _ _ h=>by simp[h.symm]) (λ hn=>absurd (f2 ⟨g4 h c.2,c.1⟩) hn)];simp[c]
    . rw[sum_eq_zero λ b hb=>by simp[show a≠b from λ e=>c (e.symm ▸ ⟨(f1 hb).2,(f1 (f1 hb).1).2⟩)]];simp[c],
    t1_s t1_i _ _ λ _ _ _=>bs,sc rfl λ b hb=>by rw[<-t1_g,t1_R b (g3 b (f1 hb).1),<-s0 b (f1 hb).1],<-sum_mul];congr 1;mc (card_biUnion λ a1 h1 a2 h2=>d0 (f1 h1).1 (f1 h2).1).symm
  set B:=O\G.biUnion R;set D:=(G.filter E).biUnion R;set gB:=eg n λ a=>I(k<=W a n)
  l g5:gB<=(27/32:Z)^n:=(by
   simp only[gB,t1_g];rf le_trans ?_ (by rw[(bn:(4/3:Z)/(2-4/3)=2)];dsimp[k];rw[pow_mul,<-mul_pow];nm : (3/4:Z)^k*(4/3/(2-4/3))^n=(27/32:Z)^n).le
   rf t1_w t1_i.nn bn (t1_z (r:=4/3) bn bn) (C:=(3/4:Z)^k) bp js λ a=>?_;split_ifs with h
   . J (by rw[<-mul_pow];nm : (1:Z)=(3/4:Z)^k*(4/3:Z)^k).trans_le (ml (pow_le_pow_right₀ bn h) bp)
   . po)
  l b0:(B.card:Z)*u=gB:=(by l h1:(B.card:Z)*u+((G.biUnion R).card:Z)*u=1:=(by rw[<-add_mul,<-Nat.cast_add,card_sdiff_add_card_eq_card (bS G),show O.card=2^(k-1) by simpa[O,M,t1_p,show ∀r,vv 0 r=fe from λ _=>se _ _] using t1_3 (n:=0) (m:=k) (a:=fe) (λ i=>i.elim0) (by simp[psum];om),Nat.cast_pow,Nat.cast_ofNat];dsimp[u];J mul_inv_cancel₀ bp);o h2:=e0 λ _=>True;simp only[true_and,filter_true] at h2;l:eg n (λ a=>I(W a n<k))+gB=1:=(by rw[<-E_geom2_add ⟨1,js⟩ ⟨1,js⟩,show (λ a:F(n)=>I(W a n<k)+I(k<=W a n))=λ _=>1 by ext a;si<;>first|(nm;done)|om,E_geom2_const]);li)
  l s1:lp S (λ N=>N % M∈D)<=lp S (λ N=>E (vv n N)):=t1_l λ N h r=>let ⟨a,ha,hr⟩:=u1 r;(r3 a (f1 ha).1 (hodd N h)).mpr hr ▸ (f1 ha).2
  l s2:lp S (λ N=>E (vv n N))<=lp S (λ N=>N % M∈D ∪ B):=t1_l λ N h hE=>by
   bc hl:W (vv n N) n<k
   . o hG:=g4 (λ i=>(Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two bo).mp (by o:=t1_A (hodd N h) i.1;om)) hl;J mem_union_left _ (u2 ⟨vv n N,f2 ⟨hG,hE⟩,(r3 _ hG (hodd N h)).mp rfl⟩)
   . J mem_union_right _ (mem_sdiff.mpr ⟨o0 (hodd N h),λ g=>let ⟨a,ha,hr⟩:=u1 g;hl ((r3 a ha (hodd N h)).mpr hr ▸ (f1 ha).2)⟩)
  l g6:(D.card:Z)*u<=eg n (λ a=>I(E a)):=(by rw[<-e0 E];J E_geom2_mono js (λ _=>by si<;>first|(nm;done)|tauto) ⟨1,js⟩);l g7:eg n (λ a=>I(E a))<=(D.card:Z)*u+gB:=(by rw[<-e0 E,<-E_geom2_add ⟨1,js⟩ ⟨1,js⟩];J E_geom2_mono js (λ a=>by split_ifs with h1 h2 h3<;>first|(nm;done)|(exfalso;J h2 ⟨h1,bo⟩)) ⟨2,js⟩);o h1:=abs_le.mp (hT D (bS _));o h2:=abs_le.mp (hT (D ∪ B) (union_subset (bS _) sdiff_subset));rw[card_union_of_disjoint (disjoint_left.mpr λ _ a b=>(mem_sdiff.mp b).2 (let ⟨c,hc,r⟩:=u1 a;u2 ⟨c,(f1 hc).1,r⟩)),Nat.cast_add,add_mul,b0] at h2;l p0:((2:Z)^k)⁻¹<=(27/32:Z)^n:=(by rw[<-inv_pow];dsimp[k];rw[pow_mul];J pow_le_pow_left₀ bp bn n);o:=E_geom2_nonneg (f:=λ a:F(n)=>I(k<=W a n)) js;rf abs_le.mpr ⟨?_,?_⟩<;>mm[ml p0 hC0,(bp:(0:Z)<=(27/32:Z)^n)]
end
end Collatz.P.S0019Aux
namespace Collatz.P.S0019Aux
noncomputable section
namespace T4
open Classical Real
open Fin (cons_zero cons_succ sum_univ_succ castAdd)
open Nat (cast_add cast_one cast_zero cast_sub cast_ofNat succ_add add_sub_of_le add_eq_zero_iff)
open Finset hiding max min sup inf
open Lean.Parser.Tactic (simpLemma location locationHyp rwRule)
local macro "U":term=>`(ℝ)
local macro "V":term=>`(ℕ)
local macro "Z":term=>`(ℤ)
local macro "z":term=>`(by positivity)
local macro "D":term=>`(by omega)
local macro "S":term=>`(by norm_num)
local macro "y":term=>`(by linarith)
local macro "br":term=>`(by ring)
local macro "ec" t0:term:tactic=>`(tactic| exact_mod_cast $t0)
local macro "d":tactic=>`(tactic| split_ifs)
local macro "K":tactic=>`(tactic| omega)
local macro "ln":tactic=>`(tactic| linarith)
local macro "nn":tactic=>`(tactic| norm_num)
local macro "pc":tactic=>`(tactic| push_cast)
local macro "q":term=>`(E_pascal)
lemma a4 {m} {f:(Fin m->V)->U} (h:∀ b,0<=f b):0<=q m f:=E_pascal_nonneg h
lemma a5 {m} {f g:(Fin m->V)->U} (h1:∀ b,0<=f b) (h2:∀ b,f b<=g b) (h3:∃ B,∀ b,g b<=B):q m f<=q m g:=E_pascal_mono h1 h2 h3
lemma a6 {m} (c:U) (f:(Fin m->V)->U):q m (λ b=>c*f b)=c*q m f:=E_pascal_smul c f
lemma a7 (m:V) (c:U):q m (λ _=>c)=c:=E_pascal_const m c
lemma a8 {m} {f g:(Fin m->V)->U} (hf:∃ B,∀ b,|f b|<=B) (hg:∃ B,∀ b,|g b|<=B):q m (λ b=>f b+g b)=q m f+q m g:=E_pascal_add hf hg
lemma mL {a b c:U} (h:a<=b) (hc:0<=c):c*a<=c*b:=mul_le_mul_of_nonneg_left h hc
lemma mR {a b c:U} (h:a<=b) (hc:0<=c):a*c<=b*c:=mul_le_mul_of_nonneg_right h hc
lemma a9 {a b:U} (ha:0<=a) (hb:b<=1):b*a<=a:=mul_le_of_le_one_left ha hb
lemma ba {a b:U} (ha:0<=a) (hb:b<=1):a*b<=a:=mul_le_of_le_one_right ha hb
lemma eL {a b:U} (h:a<=b):exp a<=exp b:=exp_le_exp.mpr h
local macro "sc":term=>`(ZMod.stdAddChar)
local macro "T":term=>`(psum)
local macro "fh":term=>`(firstHit)
local macro "I" t0:term:tactic=>`(tactic| exact $t0)
local macro "p" t0:term:tactic=>`(tactic| refine $t0)
local macro "nl":tactic=>`(tactic| nlinarith)
local macro "C" "[" ts:term,* "]":tactic=>`(tactic| linarith [$ts,*])
local macro "na" "[" ts:term,* "]":tactic=>`(tactic| nlinarith [$ts,*])
local macro "A" h0:ident ":" p0:term:tactic=>`(tactic| by_cases $h0 : $p0)
abbrev M (k:V):=Fin k->V
lemma mn {a b:U} (ha:0<=a) (hb:0<=b):0<=a*b:=mul_nonneg ha hb
lemma bb {α} [Preorder α] {a b:α} (h:a<b):a<=b:=le_of_lt h
lemma bc {a:U} (h:0<a):|a|=a:=abs_of_pos h
lemma bd {a b c:U} (hc:0<c):a<=b/c↔a*c<=b:=le_div_iff₀ hc
lemma bf {a b c vd:U} (hb:0<b) (hd:0<vd):a/b<=c/vd↔a*vd<=c*b:=div_le_div_iff₀ hb hd
lemma di {a b c:U} (hc:0<c):a/c<=b↔a<=b*c:=div_le_iff₀ hc
lemma pL {a b:U} (ha:0<=a) (h:a<=b) (n:V):a^n<=b^n:=pow_le_pow_left₀ ha h n
lemma bg {a b c:U} (ha:0<=a) (h:a<=b) (hc:0<=c):a^c<=b^c:=rpow_le_rpow ha h hc
local macro "rg":tactic=>`(tactic| ring)
local macro "ct" h0:ident:tactic=>`(tactic| by_contra $h0)
local macro "pn" h0:locationHyp:tactic=>`(tactic| push Not at $h0)
local macro "bnl":term=>`(by nlinarith)
lemma dR {a b c:U} (h:a<=b) (hc:0<=c):a/c<=b/c:=div_le_div_of_nonneg_right h hc
lemma e1 {a:U} (h:a<=0):exp a<=1:=exp_le_one_iff.mpr h
lemma mM {a b c vd:U} (h1:a<=b) (h2:c<=vd) (hc:0<=c) (hb:0<=b):a*c<=b*vd:=mul_le_mul h1 h2 hc hb
lemma pR {a:U} (ha:1<=a) {m n:V} (h:m<=n):a^m<=a^n:=pow_le_pow_right₀ ha h
local macro "po":tactic=>`(tactic| positivity)
local macro "Y" "[" s0:simpLemma,* "]" l0:(location)?:tactic=>`(tactic| simp only [$s0,*] $[$l0]?)
local macro "I1" "(" p0:term ")":term=>`(@ite ℝ $p0 (Classical.propDecidable _) 1 0)
local macro "be" t0:term:term=>`(by exact_mod_cast $t0)
local macro "cg":tactic=>`(tactic| congr 1)
local macro "fc":term=>`(Fin.cons)
local macro "cl":term=>`(Nat.ceil)
local macro "lr":term=>`(le_rfl)
local macro "wP":term=>`(wPascal)
local macro "n0":term=>`(Nat.zero_le)
local macro "lc":term=>`(Nat.le_ceil)
lemma cN (a:V):0<=(a:U):=Nat.cast_nonneg a
lemma eP (vx:U):0<=exp vx:=bb (exp_pos vx)
lemma bh (vx:U):0<=sqrt vx:=sqrt_nonneg vx
lemma bi (vp:Prop) [Decidable vp]:0<=I1(vp):=by d <;> nn
lemma bj (vp:Prop) [Decidable vp]:I1(vp)<=1:=by d <;> nn
lemma bl (a b:U):a/b=a*b⁻¹:=div_eq_mul_inv a b
lemma aM (a b:U):|a*b|=|a| * |b|:=abs_mul a b
lemma oM {α} [MulOneClass α] (a:α):1*a=a:=one_mul a
lemma mO {α} [MulOneClass α] (a:α):a*1=a:=mul_one a
lemma mA {α} [Semigroup α] (a b c:α):a*b*c=a*(b*c):=mul_assoc a b c
lemma eA (a b:U):exp (a+b)=exp a*exp b:=exp_add a b
lemma rN {a b:U} (h:0<=a):a^(-b)=(a^b)⁻¹:=rpow_neg h b
lemma bm (vx:U):vx+1<=exp vx:=add_one_le_exp vx
lemma bn {a b:U} (ha:0<=a) (hb:1<=b):a<=a*b:=le_mul_of_one_le_right ha hb
lemma bo {α} {f g:α->U} (hg:Summable g) (h0:∀ vx,0<=f vx) (hl:∀ vx,f vx<=g vx):Summable f:=hg.of_norm_bounded λ vx=>by rw[norm_of_nonneg (h0 vx)];I hl vx
lemma iP {α} {vp:Prop} {inst:Decidable vp} {a b:α} (h:vp):(if vp then a else b)=a:=by simp[h]
lemma iN {α} {vp:Prop} {inst:Decidable vp} {a b:α} (h:¬vp):(if vp then a else b)=b:=by simp[h]
lemma dP {α} {vp:Prop} {inst:Decidable vp} {a:vp->α} {b:¬vp->α} (h:vp):(if hp:vp then a hp else b hp)=a h:=by simp[h]
local macro "J" h0:ident ":" t0:term ":=" v0:term:tactic=>`(tactic| have $h0 : $t0 := $v0)
local macro "J" h0:ident ":=" v0:term:tactic=>`(tactic| have $h0 := $v0)
local macro "J" ":" t0:term ":=" v0:term:tactic=>`(tactic| have : $t0 := $v0)
local macro "J" ":=" v0:term:tactic=>`(tactic| have := $v0)
local macro "x" h0:Lean.binderIdent ":=" v0:term:tactic=>`(tactic| set $h0 := $v0)
local macro "u" "[" r0:rwRule,* "]" l0:(location)?:tactic=>`(tactic| rw [$r0,*] $[$l0]?)
local macro "e":term=>`(Real.exp)
local macro "v" "[" s0:simpLemma,* "]" l0:(location)?:tactic=>`(tactic| dsimp only [$s0,*] $[$l0]?)
local macro "v" l0:(location)?:tactic=>`(tactic| dsimp only $[$l0]?)
local macro "w" "[" s0:simpLemma,* "]" l0:(location)?:tactic=>`(tactic| simp [$s0,*] $[$l0]?)
local macro "sR" "[" s0:simpLemma,* "]" l0:(location)?:tactic=>`(tactic| simp only [$s0,*, ↓reduceIte] $[$l0]?)
local macro "lo" "[" ts0:term,* "]":tactic=>`(tactic| linarith only [$ts0,*])
local macro "no" "[" ts0:term,* "]":tactic=>`(tactic| nlinarith only [$ts0,*])
local macro "uf" s0:ident+ l0:(location)?:tactic=>`(tactic| unfold $s0* $[$l0]?)
local macro "ob" p0:rcasesPat ":=" t0:term:tactic=>`(tactic| obtain $p0 := $t0)
local macro "sI" h0:Lean.binderIdent+:tactic=>`(tactic| split_ifs with $h0*)
local macro "sr" "[" s0:rwRule,* "]" l0:(location)?:tactic=>`(tactic| simp_rw [$s0,*] $[$l0]?)
local macro "sa" "[" s0:simpLemma,* "]" "=>" t0:term:tactic=>`(tactic| simpa [$s0,*] using $t0)
local macro "su" t0:term:tactic=>`(tactic| simpa using $t0)
local macro "pC" "[" s0:simpLemma,* "]":tactic=>`(tactic| push_cast [$s0,*])
local macro "nn" "[" s0:simpLemma,* "]":tactic=>`(tactic| norm_num [$s0,*])
local macro "u0":term=>`((0:U))
local macro "u1":term=>`((1:U))
local macro "u3":term=>`((2:U))
local macro "u9":term=>`((9:U))
local macro "u4":term=>`((20:U))
local macro "aa":term=>`(Fin.cast)
local macro "ab":term=>`(Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd)
local macro "ad":term=>`(rpow_pos_of_pos)
local macro "ae":term=>`(zpow_natCast)
local macro "af":term=>`(Int.toNat_of_nonneg)
local macro "ag":term=>`(exp_nat_mul)
local macro "ah":term=>`(cast_add)
local macro "ai":term=>`(add_zero)
local macro "aj":term=>`(add_sub_of_le)
local macro "ak":term=>`(Nat.add_le_add_iff_right)
local macro "al":term=>`(norm_of_nonneg)
local macro "am":term=>`(Nat.sub_add_cancel)
local macro "an":term=>`(AddChar.map_add_eq_mul)
local macro "ao":term=>`(Nat.add_sub_cancel)
local macro "ap":term=>`(mul_comm)
local macro "aq":term=>`(add_assoc)
local macro "ar":term=>`(Complex.norm_real)
local macro "au":term=>`(Nat.succ_sub_succ)
local macro "av":term=>`(card_filter)
local macro "aw":term=>`(log_nonneg)
local macro "ax":term=>`(exp_pos)
local macro "ay":term=>`(Nat.ceil_lt_add_one)
local macro "az":term=>`(sum_univ_succ)
local macro "aA":term=>`(norm_mul)
local macro "aB":term=>`(pow_succ)
local macro "aC":term=>`(pow_pos)
local macro "aD":term=>`(cast_ofNat)
local macro "aE":term=>`(sum_le_sum)
local macro "aF":term=>`(div_nonneg)
local macro "aG":term=>`(cons_zero)
local macro "aH":term=>`(mem_filter)
local macro "aI":term=>`(sum_congr)
local macro "aJ":term=>`(rpow_nonneg)
local macro "aK":term=>`(exp_neg)
local macro "aL":term=>`(zero_add)
local macro "aN":term=>`(mul_zero)
local macro "aO":term=>`(tsum_mul_right)
local macro "aP":term=>`(norm_nonneg)
local macro "aQ":term=>`(sum_eq_single)
local macro "aR":term=>`(mul_div_assoc')
local macro "aS":term=>`(cast_zero)
local macro "aT":term=>`(castAdd)
local macro "aU":term=>`(exp_one_lt_d9)
local macro "aV":term=>`(log_pow)
local macro "aW":term=>`(log_le_log)
local macro "aX":term=>`(one_le_exp)
local macro "aY":term=>`(zpow_add₀)
local macro "aZ":term=>`(Nat.find_spec)
local macro "a2":term=>`(lt_of_lt_of_le)
local macro "a3":term=>`(congrArg)
def D0:V:=3000
def ep:U:=e (-30000)
def dl:U:=ep^2
lemma bp:0<ep:=ax _
lemma bq:0<dl:=sq_pos_of_pos bp
lemma bs (a:Prop) [Decidable a]:(if a then e (-dl) else 1)<=1:=by d;{I e1 (by C[bq])};I lr
lemma bt (k:V) (a:1<=k):u3^k<e (k:U):=by u[show e (k:U)=e 1^k by u[<- ag,mul_one]];I pow_lt_pow_left₀ exp_one_gt_two S D
lemma bu (k:V) (a:1<=k):e (-(k:U))<(u3^k)⁻¹:=by u[aK];I inv_strictAnti₀ z (bt k a)
lemma bv {a:U} (f:0<=a) (c:a<=1/2):e a<=1+2*a:=by
 J b:e a<=(1-a)⁻¹:=by u[<- inv_inv (e a),<- aK];I inv_anti₀ y (by C[bm (-a)])
 I b.trans ((inv_le_iff_one_le_mul₀ y).mpr bnl)
lemma bw:ep<1/18:=by J h:(18:U)<e 30000:=((S:(18:U)<2^5).trans (bt 5 S)).trans_le (eL S);u[ep,aK,inv_lt_comm₀ (ax _) S];ln
lemma eh:ep<1/2:=bw.trans S
lemma bx (a:V):0<=wG2 a:=by uf wG2;d<;>po
lemma bz (b:V):0<=wPascal b:=by uf wPascal;d<;>po
lemma bA:∑' a:V,wG2 a=1:=by sa[E_geom2]=>E_geom2_const 1 1
lemma bB:∑' b:V,wP b=1:=by sa[E_pascal]=>a7 1 1
lemma bC:wPascal 3=(4:U)⁻¹:=by nn[wPascal]
lemma bD:Summable wG2:=by ct h;C[tsum_eq_zero_of_not_summable h,bA]
lemma bE:Summable wP:=by ct h;C[tsum_eq_zero_of_not_summable h,bB]
lemma bF (a b:U):∑' c:V,wP c*(if c=3 then a else b)=a/4+3*b/4:=by
 J h:Summable λ c:V=>wP c*(if c=3 then a else b):=(bE.mul_right (max |a| |b|)).of_norm_bounded λ c=>by u[aA,al (bz c)];I mL (by d<;>[I le_max_left _ _;I le_max_right _ _]) (bz c)
 J g:=bE.tsum_eq_add_tsum_ite 3;u[bB,bC] at g;J f:∑' c:V,(if c=3 then 0 else wP c)=3/4:=y;u[h.tsum_eq_add_tsum_ite 3,show (∑' c:V,if c=3 then 0 else wP c*(if c=3 then a else b))=(∑' c:V,if c=3 then 0 else wP c)*b by u[<- aO];cg;ext c;d<;>simp];sR[bC,f];rg
abbrev Z3 (n:V):=ZMod (3^n)
abbrev N3 {n:V} (X:Z3 n):=¬(3∣X.val)
variable {n:V} {X:Z3 n}
def u2 (n:V):(Z3 n)ˣ:=ZMod.unitOfCoprime 2 ((S:Nat.Coprime 2 3).pow_right n)
lemma bG (n:V):((u2 n:(Z3 n)ˣ):Z3 n)=2:=by w[u2]
lemma bH (n:V):(((u2 n)⁻¹:(Z3 n)ˣ):Z3 n)=(2:Z3 n)⁻¹:=by
 J a:(2:Z3 n)*(((u2 n)⁻¹:(Z3 n)ˣ):Z3 n)=1:=by u[<- bG n,<- Units.val_mul,mul_inv_cancel,Units.val_one]
 u[<- mO (((u2 n)⁻¹:(Z3 n)ˣ):Z3 n),<- ZMod.mul_inv_of_unit (2:Z3 n) ⟨u2 n,bG n⟩,<- mA,ap _ (2:Z3 n),a,oM]
def z2 (n:V) (k:Z):Z3 n:=(((u2 n)^k:(Z3 n)ˣ):Z3 n)
def sf (a:U):U:=a-(round a:U)
lemma bI (a:U) (k:Z):sf (a+(k:U))=sf a:=by w[sf,round_add_intCast]
lemma bJ {a:U} (h:|a|<1/2):sf a=a:=by u[sf,round_eq_zero_iff.mpr ⟨by C[(abs_lt.mp h).1],by C[(abs_lt.mp h).2]⟩];simp
lemma bK (k:V) (a:U):sf ((k:U)*sf a)=sf ((k:U)*a):=by u[show (k:U)*sf a=(k:U)*a+((-(k*round a):Z):U) by w[sf];rg,bI]
lemma bL (n k:V) (a:Z3 n):sf ((((k:Z3 n)*a).val:U)/3^n)=sf ((k:U)*((a.val:U)/3^n)):=by J b:(k:U)*(a.val:U)=3^n*((k*a.val/3^n:V):U)+(((k*a.val)%3^n:V):U):=be (Nat.div_add_mod (k*a.val) (3^n)).symm;u[ZMod.val_mul,ZMod.val_natCast,Nat.mod_mul_mod,show (k:U)*((a.val:U)/3^n)=(((k*a.val)%3^n:V):U)/3^n+(((k*a.val/3^n:V):Z):U) by field_simp [(z:u0<3^n).ne'];u[Int.cast_natCast];ln,bI]
def th (n:V) (X:Z3 n) (j:V) (l:Z):U:=sf (((X*(3:Z3 n)^(2*j)*z2 n (1-l)).val:U)/3^n)
lemma bM (n:V) (X:Z3 n) (j:V) (l:Z):th n X (j+1) l=sf (9*th n X j l):=by u[th,show X*(3:Z3 n)^(2*(j+1))*z2 n (1-l)=((9:V):Z3 n)*(X*(3:Z3 n)^(2*j)*z2 n (1-l)) by pc;u[show 2*(j+1)=2*j+2 by K,pow_add];rg,bL];sa[th]=>(bK 9 _).symm
lemma bO (n:V) (X:Z3 n) (j:V) (l:Z):th n X j (l-1)=sf (2*th n X j l):=by u[th,show X*(3:Z3 n)^(2*j)*z2 n (1-(l-1))=((2:V):Z3 n)*(X*(3:Z3 n)^(2*j)*z2 n (1-l)) by u[show 1-(l-1)=1+(1-l) by rg,show z2 n (1+(1-l))=2*z2 n (1-l) by w[z2,zpow_add,bG]];pc;rg,bL];sa[th]=>(bK 2 _).symm
lemma bP (n:V) (X:Z3 n) (j:V) (l:Z):∀ a:V,th n X (j+a) l=sf (9^a*th n X j l)
 | 0=>by w[th,sf]
 | a+1=>by u[<- aq,bM,bP n X j l a,show u9^(a+1)*th n X j l=9*(9^a*th n X j l) by u[aB];rg];su bK 9 _
lemma bQ (n:V) (X:Z3 n) (j:V) (l:Z):∀ a:V,th n X j (l-(a:Z))=sf (2^a*th n X j l)
 | 0=>by w[th,sf]
 | a+1=>by u[ah,cast_one,<- sub_sub,bO,bQ n X j l a,show u3^(a+1)*th n X j l=2*(2^a*th n X j l) by u[aB];rg];su bK 2 _
lemma bR (s:N3 X) {j:V} (E:2*j<n) (l:Z):((3:U)^(n-2*j))⁻¹<=|th n X j l|:=by
 set a:Z3 n:=X*(3:Z3 n)^(2*j)*z2 n (1-l);J k:a≠0:=λ t=>by J m:IsUnit (z2 n (1-l)):=⟨(u2 n)^(1-l),rfl⟩;J r:3^n∣X.val*3^(2*j):=(ZMod.natCast_eq_zero_iff _ _).mp (by sa[ZMod.natCast_zmod_val]=>m.mul_left_eq_zero.mp t);J g:3^(n-2*j)*3^(2*j)∣X.val*3^(2*j):=dvd_trans (dvd_of_eq (by u[<- pow_add,am D])) r;I s (dvd_trans (dvd_pow_self 3 (D:n-2*j≠0)) ((Nat.mul_dvd_mul_iff_right (z:0<3^(2*j))).mp (by sa[ap]=>g)))
 J b:=ZMod.val_lt a;J f:3^(2*j)∣a.val:=by u[show a.val=(X.val*(z2 n (1-l)).val*3^(2*j))%3^n by u[<- ZMod.val_natCast];cg;Y[a,Nat.cast_mul,Nat.cast_pow,aD,ZMod.natCast_zmod_val];rg];I (Nat.dvd_mod_iff (pow_dvd_pow 3 D)).mpr (dvd_mul_left _ _)
 J c:(3:U)^(2*j)/3^n=((3:U)^(n-2*j))⁻¹:=by u[show (3:U)^n=3^(2*j)*3^(n-2*j) by u[<- pow_add,aj D]];field_simp
 change ((3:U)^(n-2*j))⁻¹<=|sf ((a.val:U)/3^n)|
 u[sf,abs_sub_round_eq_min,Int.fract_eq_self.mpr ⟨z,(div_lt_one z).mpr (be b)⟩,le_min_iff,<- c];p ⟨dR (be Nat.le_of_dvd (Nat.pos_of_ne_zero λ h=>k ((ZMod.val_eq_zero a).mp h)) f) z,?_⟩;u[show 1-(a.val:U)/3^n=((3^n-a.val:V):U)/3^n by u[cast_sub (bb b)];pc;field_simp];I dR (be Nat.le_of_dvd D (Nat.dvd_sub (pow_dvd_pow 3 D) f)) z
def W (n:V) (X:Z3 n) (j:V) (l:Z):Prop:=j<n/2/\ep < |th n X j l|
def B (n:V) (X:Z3 n) (j:V) (l:Z):Prop:=j<n/2/\ |th n X j l|<=ep
lemma bT {n:V} (c:Z3 n) (s:ep < |sf ((c.val:U)/3^n)|):‖(1+sc c)/2‖<=e (-dl):=by
 set f:U:=(c.val:U)/3^n;set b:=sf f;x a:=Real.pi*b;J h:sc c=Complex.exp (((2*a:U):ℂ)*Complex.I):=by
  u[ZMod.stdAddChar_apply,ZMod.toCircle_apply];J k:(c.val:ℂ)/((3^n:V):ℂ)=(b:ℂ)+(round f:ℂ):=by J E:(c.val:U)/((3^n:V):U)=b+(round f:U):=(by w[b,sf,f]);u[<- Complex.ofReal_natCast,<- Complex.ofReal_natCast,<- Complex.ofReal_div,<- Complex.ofReal_intCast,<- Complex.ofReal_add,E]
  u[show 2*Real.pi*Complex.I*(c.val:ℂ)/((3^n:V):ℂ)=((2*a:U):ℂ)*Complex.I+(round f:Z)*(2*Real.pi*Complex.I) by u[mul_div_assoc,k];dsimp[a];pc;rg,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mO]
 J t:‖(1+sc c)/2‖^2=cos a^2:=by u[h,norm_div,show ‖(2:ℂ)‖=2 by nn,div_pow];J l:=Complex.sq_norm_sub_sq_re (1+Complex.exp (((2*a:U):ℂ)*Complex.I));Y[Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,aL,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im] at l;J F:cos (2*a)=2*cos a^2-1:=cos_two_mul a;na[cos_sq_add_sin_sq (2*a)]
 J m:4*b^2<=sin a^2:=by J r:=mul_abs_le_abs_sin (by u[aM,bc pi_pos];J g:|b|<=1/2:=abs_sub_round f;na[g,pi_pos]:|a|<=Real.pi/2);u[aM,bc pi_pos,show 2/Real.pi*(Real.pi*|b|)=2*|b| by field_simp [pi_pos.ne']] at r;have:=(sq_le_sq₀ (z:0<=2*|b|) (abs_nonneg _)).mpr r;u[sq_abs] at this;na[sq_abs b]
 J j:ep^2<b^2:=by sa[sq_abs]=>(sq_lt_sq₀ (bb bp) (abs_nonneg b)).mpr s
 J G:e (-4*b^2)<=e (-dl)^2:=by u[sq (e (-dl)),<- eA];I eL (by u[dl];C[sq_nonneg ep])
 I (sq_le_sq₀ (aP _) (exp_nonneg _)).mp (by C[cos_sq_add_sin_sq a,bm (-4*b^2)])
def R (n:V) (X:Z3 n):V->V->Z->U
 | 0,_,_=>1
 | k+1,j,l=>∑' b:V,wP b*(if b=3/\W n X j (l+3) then e (-dl) else 1)*R n X k (j+1) (l+(b:Z))
def Q (n:V) (X:Z3 n) (j:V) (l:Z):U:=(if W n X j l then e (-dl) else 1)*R n X (n/2-1-j) (j+1) l
lemma bU (n:V) (X:Z3 n):∀ (k j:V) (l:Z),0<=R n X k j l/\R n X k j l<=1
 | 0,_,_=>⟨by nn[R],by nn[R]⟩
 | k+1,j,l=>by
  Y[R];J a:∀ b:V,0<=wP b*(if b=3/\W n X j (l+3) then e (-dl) else 1)*R n X k (j+1) (l+(b:Z))/\
    wP b*(if b=3/\W n X j (l+3) then e (-dl) else 1)*R n X k (j+1) (l+(b:Z))<=wP b:=λ b=>by
   J c:=bU n X k (j+1) (l+(b:Z));I ⟨mn (mn (bz b) (by d<;>po)) c.1,(ba (mn (bz b) (by d<;>po)) c.2).trans (ba (bz b) (bs _))⟩
  J f:=bo bE (λ b=>(a b).1) λ b=>(a b).2;I ⟨tsum_nonneg λ b=>(a b).1,(f.tsum_le_tsum (λ b=>(a b).2) bE).trans_eq bB⟩
lemma bV (n:V) (X:Z3 n) (j:V) (l:Z):0<=Q n X j l/\Q n X j l<=1:=by
 J a:=bU n X (n/2-1-j) (j+1) l;u[Q];d
 . I ⟨mn (eP _) a.1,(a9 a.1 (e1 (by C[bq]))).trans a.2⟩
 . su a
lemma bW (n:V) (X:Z3 n) {j:V} (a:n/2<=j) (l:Z):Q n X j l=1:=by w[Q,show ¬W n X j l by intro h;J:=h.1;K,show n/2-1-j=0 by K,R]
def zt (n r l:V):Z3 n:=(3:Z3 n)^r*((2:Z3 n)⁻¹)^l
lemma bX {k:V} (b:M k):T b 0=0:=by w[psum]
lemma bY (a:V) {k:V} (b:M k) (r:V):T (fc a b) (r+1)=a+T b r:=by w[psum,az]
def tc (n:V) (X:Z3 n) (b l m:V):ℂ:=E_geom2C m (λ a=>sc (-(X*∑ r:Fin m,zt n (b+r.1) (l+T a (r.1+1)))))
lemma bZ:∀ (k:V) (c:ℂ) (F:M k->ℂ),E_geom2C k (λ a=>c*F a)=c*E_geom2C k F
 | 0,_,_=>rfl
 | k+1,c,F=>by Y[E_geom2C,bZ k c];sr[<- mA,ap _ c,mA];u[tsum_mul_left]
lemma ns {n:V} (a:Z3 n):‖sc a‖=1:=by u[ZMod.stdAddChar_apply];I Circle.norm_coe _
lemma b0 {F:V->V->ℂ} {G:V->U} (hF:∀ a b,‖F a b‖<=1) (hG0:∀ b,0<=G b) (hG1:∀ b,G b<=1)
    (hp:∀ b,2<=b->‖∑ a∈Ico 1 b,((u3⁻¹^b:U):ℂ)*F a (b-a)‖<=wP b*G b):‖∑' a:V,(wG2 a:ℂ)*∑' b:V,(wG2 b:ℂ)*F a b‖<=∑' b:V,wP b*G b:=by
 set f:V×V->ℂ:=λ g=>(wG2 g.1:ℂ)*((wG2 g.2:ℂ)*F g.1 g.2);J j:Summable f:=(bD.mul_of_nonneg bD bx bx).of_norm_bounded λ g=>by Y[f,aA,ar,al (bx _)];I mL (ba (bx g.2) (hF g.1 g.2)) (bx g.1)
 J t:∀ a,Summable λ b=>f (a,b):=λ a=>(bD.mul_left (wG2 a)).of_norm_bounded λ b=>by Y[f,aA,ar,al (bx _)];I mL (ba (bx b) (hF a b)) (bx a)
 J r:(∑' a:V,(wG2 a:ℂ)*∑' b:V,(wG2 b:ℂ)*F a b)=∑' g:V×V,f g:=by u[j.tsum_prod' t];cg;ext a;u[<- tsum_mul_left]
 J H:(∑' a,(wG2 a:ℂ)*∑' b,(wG2 b:ℂ)*F a b)=∑' b,∑ a∈Ico 1 b,((u3⁻¹^b:U):ℂ)*F a (b-a):=by
  u[r,<- Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq f,show (∑' c,f (ab c))=∑' c,(f∘ab) c from rfl,(Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr j).tsum_sigma' λ _=>(hasSum_fintype _).summable];cg;ext b;u[tsum_fintype,show (∑ h,(f∘ab) ⟨b,h⟩)=∑ h:Finset.antidiagonal b,f h.1 from rfl,sum_coe_sort,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (λ a c=>f (a,c)),<- sum_subset (s₁:=Ico 1 b) (λ h s=>by simp at s ⊢;K)]
  . p aI rfl λ a n=>?_;Y[mem_Ico] at n;sR[f,wG2,show a≠0 by K,show b-a≠0 by K];u[<- mA,<- Complex.ofReal_mul,<- pow_add,aj D]
  . intro a n E;Y[mem_range,mem_Ico] at n E;rcases (D:a=0\/b-a=0) with rfl|r<;>w[f,wG2,r]
 J l:=bo bE (λ b=>mn (bz b) (hG0 b)) λ b=>ba (bz b) (hG1 b);J m:∀ b,‖∑ a∈Ico 1 b,((u3⁻¹^b:U):ℂ)*F a (b-a)‖<=wP b*G b:=λ b=>by A L:2<=b;{I hp b L};u[show Ico 1 b=∅ by ext h;simp;K,sum_empty,norm_zero];I mn (bz b) (hG0 b)
 J k:=bo l (λ _=>aP _) m;u[H];I (norm_tsum_le_tsum_norm k).trans (k.tsum_le_tsum m l)
lemma b1 (n:V) (X:Z3 n) (r:V) (hr:r<=1):∀ (k j l:V),2*j+2*k+r=n->‖tc n X (2*j) l (2*k+r)‖<=R n X k j (l:Z)
 | 0,j,l,_=>by
  rcases (D:r=0\/r=1) with rfl|rfl
  . w[tc,E_geom2C,R]
  . Y[tc,E_geom2C,R,Nat.mul_zero]
    J hn:∀ a:V,‖(wG2 a:ℂ)*sc (-(X*∑ r:Fin 1,zt n (2*j+r.1) (l+T (fc a Fin.elim0) (r.1+1))))‖<=wG2 a:=λ a=>by u[aA,ar,al (bx a),ns,mO]
    J hs:=bo bD (λ _=>aP _) hn;I (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hn bD).trans_eq bA)
 | k+1,j,l,hl=>by
  x m:=2*k+r;u[show 2*(k+1)+r=m+2 by K];Y[tc,E_geom2C,R];set s:V->ℂ:=λ a=>sc (-(X*zt n (2*j) (l+a)));set F:V->V->ℂ:=λ c f=>s c*sc (-(X*zt n (2*j+1) (l+(c+f))))*tc n X (2*(j+1)) (l+(c+f)) m;J H:∀ c f,E_geom2C m (λ g=>sc (-(X*∑ i:Fin (m+2),zt n (2*j+i.1) (l+T (fc c (fc f g)) (i.1+1)))))=F c f:=λ c f=>by
   J ht:∀ g:M m,sc (-(X*∑ i:Fin (m+2),zt n (2*j+i.1) (l+T (fc c (fc f g)) (i.1+1))))=(s c*sc (-(X*zt n (2*j+1) (l+(c+f)))))*sc (-(X*∑ i:Fin m,zt n (2*(j+1)+i.1) (l+(c+f)+T g (i.1+1)))):=λ g=>by
    u[<- an,<- an,<- neg_add,<- neg_add,<- mul_add,<- mul_add];apply a3 (λ t=>sc (-(X*t)));u[az,az,aq (zt n (2*j) (l+c))];J h1:T (fc c (fc f g)) 1=c:=by u[bY,bX,ai]
    J h2:T (fc c (fc f g)) 2=c+f:=by u[bY,bY,bX,ai]
    Y[Fin.val_zero,Fin.val_succ,ai,Nat.zero_add,h1,h2];I a3 (_+·) (a3 (_+·) (aI rfl λ i _=>by u[show 2*j+(i.1+1+1)=2*(j+1)+i.1 by K,show T (fc c (fc f g)) (i.1+1+1+1)=c+f+T g (i.1+1) by u[bY,bY];K,show l+(c+f+T g (i.1+1))=l+(c+f)+T g (i.1+1) by K]))
   sr[ht];u[bZ];rfl
  sr[H];set G:V->U:=λ b=>(if b=3/\W n X j ((l:Z)+3) then e (-dl) else 1)*R n X k (j+1) ((l:Z)+(b:Z));J E:∀ b,‖tc n X (2*(j+1)) (l+b) m‖<=R n X k (j+1) ((l:Z)+(b:Z)):=λ b=>by sa[ah]=>b1 n X r hr k (j+1) (l+b) D
  simpa only [G,mA] using b0 (F:=F) (G:=G)
   (λ c f=>by Y[F,s,aA,ns,oM];I (E _).trans (bU n X k (j+1) _).2)
   (λ b=>mn (by d<;>po) (bU n X k (j+1) _).1)
   (λ b=>(a9 (bU n X k (j+1) _).1 (bs _)).trans (bU n X k (j+1) _).2)
   (λ b hb=>by
    J h4:∑ c∈Ico 1 b,((u3⁻¹^b:U):ℂ)*F c (b-c)=(((u3⁻¹^b:U):ℂ)*∑ c∈Ico 1 b,s c)*(sc (-(X*zt n (2*j+1) (l+b)))*tc n X (2*(j+1)) (l+b) m):=by u[mul_sum,sum_mul];p aI rfl λ c h7=>?_;Y[mem_Ico] at h7;Y[F,show c+(b-c)=b by K];rg
    u[h4,aA,aA,aA,ns,oM,ar,al (z:u0<=u3⁻¹^b)];A N:b=3/\W n X j ((l:Z)+3)
    . rcases N with ⟨rfl,hw⟩;u[show Ico 1 3={1,2} by ext vx;simp;K,sum_pair (S:(1:V)≠2)]
      set h:Z3 n:=X*(3:Z3 n)^(2*j)*z2 n (1-((l:Z)+3));J h0:-(X*zt n (2*j) (l+1))=-(X*zt n (2*j) (l+2))+(-h):=by
       J h6:z2 n (1-((l:Z)+3))=((2:Z3 n)⁻¹)^(l+2):=by u[show 1-((l:Z)+3)=-((l+2:V):Z) by pc;rg];Y[z2,zpow_neg,ae,<- inv_pow,Units.val_pow_eq_pow_val,bH]
       J hi:((2:Z3 n)⁻¹)^(l+1)=2*((2:Z3 n)⁻¹)^(l+2):=by u[show l+2=(l+1)+1 by K,aB _ (l+1),mul_left_comm,ZMod.mul_inv_of_unit _ ⟨u2 n,bG n⟩,mO]
       Y[h,zt,h6,hi];rg
      J h5:‖s 1+s 2‖=‖1+sc h‖:=by v[s];u[h0,an,show sc (-(X*zt n (2*j) (l+2)))*sc (-h)+sc (-(X*zt n (2*j) (l+2)))=sc (-(X*zt n (2*j) (l+2)))*sc (-h)*(1+sc h) by u[mul_add,mO,mA,<- an sc (-h) h,neg_add_cancel,AddChar.map_zero_eq_one,mO],aA,aA,ns,ns,oM,oM]
      u[h5];J L:=bT h hw.2;u[norm_div,show ‖(2:ℂ)‖=2 by nn] at L;sR[G,true_and,hw,aD];I (mM (by u[bC];ln:u3⁻¹^3*‖1+sc h‖<=wP 3*e (-dl)) (E 3) (aP _) (mn (bz 3) (eP _))).trans_eq (by u[aD];rg)
    . J h3:‖∑ c∈Ico 1 b,s c‖<=((b-1:V):U):=(norm_sum_le _ _).trans_eq (by w[s])
      u[show G b=R n X k (j+1) ((l:Z)+(b:Z)) by w[G,N]];I (mM (mL h3 z) (E b) (aP _) z).trans_eq (by u[show u3⁻¹^b*((b-1:V):U)=wPascal b by sR[wPascal,show ¬b<2 by K];rg]))
lemma b2 (n:V) (X:Z3 n):‖syracChar n X‖<=R n X (n/2) 0 0:=by
 J c:2*0+2*(n/2)+n%2=n:=D;J f:∀ {a b:V} (h:a=b),tc n X 0 0 a=tc n X 0 0 b:=by intro _ _ h;subst h;rfl
 u[show syracChar n X=tc n X 0 0 n by w[syracChar,tc,zt,offsetRevZMod],<- f c];su b1 n X (n%2) D (n/2) 0 0 c
lemma b3 (g:N3 X) {j:V} {l:Z} (c:B n X j l):j+D0<n/2:=by
 J a:((3:U)^(n-2*j))⁻¹<=e (-30000):=(bR g (by have:=c.1;K) l).trans c.2;u[aK,inv_le_inv₀ z (ax _)] at a;J b:(3:U)<=e 2:=by have:=bt 2 S;norm_num at this;ln
 J f:(3:U)^(n-2*j)<=e (2*((n-2*j:V):U)):=(pL S b _).trans_eq (by u[<- ag];ring_nf);J:15000<=n-2*j:=be (by C[exp_le_exp.mp (a.trans f)]:(15000:U)<=((n-2*j:V):U));uf D0;K
lemma b4 {a b:V} (j:a<=D0) (h:b<=D0):u9^a*2^b*ep<1/2:=by
 J k:u9<=e 3:=by u[show e 3=e 1^3 by u[<- ag];nn];I bb ((S:u9<(2.7:U)^3).trans (pow_lt_pow_left₀ (by C[exp_one_gt_d9]) S S))
 J l:u3<=e 1:=bb exp_one_gt_two;J f:u9^a<=e (3*(a:U)):=(pL S k a).trans_eq (by u[<- ag];rg);J c:u3^b<=e (b:U):=(pL S l b).trans_eq (by u[<- ag];rg);J g:u9^a*2^b*ep<=e (-1):=((mR (mM f c z z) (bb bp)).trans_eq (by u[ep,<- eA,<- eA])).trans (eL (by J:(a:U)<=3000:=be (by uf D0 at j;K:a<=3000);J:(b:U)<=3000:=be (by uf D0 at h;K:b<=3000);ln));I g.trans_lt ((bu 1 S).trans_eq S)
lemma b5 {j:V} {l:Z}:∀ a:V,(∀ t,t<=a->B n X j (l+(t:Z)))->th n X j l=2^a*th n X j (l+(a:Z))
 | 0,_=>by simp
 | a+1,h=>by J b:=bO n X j (l+((a+1:V):Z));u[show l+((a+1:V):Z)-1=l+(a:Z) by pc;rg] at b;u[b5 a (λ t c=>h t D),b,bJ (by u[aM,bc (S:u0<2)];C[(h (a+1) lr).2,bw]),aB];rg
lemma b6 {j:V} {l:Z}:∀ a:V,(∀ t,t<=a->B n X (j+t) l)->th n X (j+a) l=9^a*th n X j l
 | 0,_=>by simp
 | a+1,h=>by u[<- aq,bM,bJ (by u[aM,bc (S:u0<9)];C[(h a D).2,bw]),b6 a (λ t b=>h t D),aB];rg
def b7 (n:V) (X:Z3 n) (j0:V) (a:Z):Prop:=B n X j0 a/\¬B n X j0 (a+1)/\(0<j0->¬B n X (j0-1) a)
def b8 (n:V) (X:Z3 n) (j0:V) (a:Z):U:=log (ep/|th n X j0 a|)
def b9 (j0:V) (a:Z) (b:U) (j:V) (l:Z):Prop:=j0<=j/\l<=a/\((j-j0:V):U)*log 9+((a-l:Z):U)*log 2<=b
lemma ca {j0 c j2:V} {a b l2:Z} {j:U} (h:b9 j0 a j c b) (g:j0<=j2) (l:j2<=c) (k:b<=l2) (f:l2<=a):b9 j0 a j j2 l2:=
 ⟨g,f,by J n:((j2-j0:V):U)<=((c-j0:V):U):=be (D:j2-j0<=c-j0);J m:((a-l2:Z):U)<=((a-b:Z):U):=be (D:a-l2<=a-b);na[h.2.2,aw (S:u1<=9),aw (S:u1<=2)]⟩
lemma cb {j0:V} {a:Z} (b:0 < |th n X j0 a|) (c:V) (l':Z):b9 j0 a (b8 n X j0 a) c l'↔j0<=c/\l'<=a/\9^(c-j0)*2^(a-l').toNat*|th n X j0 a|<=ep:=by
 Y[b9,b8];constructor<;>rintro ⟨hj,hl,hle⟩<;>p ⟨hj,hl,?_⟩<;>J f:((a-l':Z):U)=(((a-l').toNat:V):U):=be (af (D:0<=a-l')).symm
 . u[f,<- aV,<- aV,<- log_mul z z] at hle;I (bd b).mp ((log_le_log_iff z (div_pos bp b)).mp hle)
 . u[f,<- aV,<- aV,<- log_mul z z];I aW z ((bd b).mpr hle)
lemma cc (hX:N3 X) {j:V} {l:Z} (H:B n X j l):∃ c:V×Z,b7 n X c.1 c.2/\b9 c.1 c.2 (b8 n X c.1 c.2) j l:=by
 x f:=th n X;J g:∃ vd:V,¬B n X j (l+(vd:Z)+1):=by
  ct ha;pn ha;J h8:=b5 (n:=n) (X:=X) (2*n) λ t _=>by cases t with | zero=>su H | succ t=>sa[ah,aq]=>ha t
  J hm:2^(2*n)*((3:U)^(n-2*j))⁻¹<=ep:=(mL (bR hX (j:=j) (by J:=H.1;K) (l+((2*n:V):Z))) (z:u0<=2^(2*n))).trans (by u[<- bc (z:u0<2^(2*n)),<- aM,<- h8];I H.2);J h1:u1<=2^(2*n)*((3:U)^(n-2*j))⁻¹:=by u[show u3^(2*n)=4^n by u[pow_mul];nn,<- bl,one_le_div z];I (pR S (Nat.sub_le n (2*j))).trans (pL S S n)
  C[eh]
 x L:=Nat.find g;x b:=l+(L:Z);J N:∀ t:V,t<=L->B n X j (l+(t:Z)):=λ t ht=>by cases t with | zero=>su H | succ t=>J h:=Nat.find_min g (D:t<L);pn h;sa[ah,aq]=>h
 J h4:=aZ g;J E:=N L lr;J k:∃ j':V,j'<=j/\∀ t,j'<=t->t<=j->B n X t b:=⟨j,lr,λ t h1 h2=>by u[show t=j by K];I E⟩;x a:=Nat.find k;ob ⟨s,F⟩:=aZ k;J h3:=F a lr s;J r:f j b=9^(j-a)*f a b:=by J h:=b6 (n:=n) (X:=X) (j:=a) (l:=b) (j-a) (λ t ht=>F (a+t) D D);rwa[aj s] at h
 J h0:¬B n X a (b+1):=λ m=>by
  J h1:=bO n X a (b+1);u[add_sub_cancel_right] at h1;J G:=bc (S:u0<2);J h2:f a b=2*f a (b+1):=by v[f];u[h1,bJ (by u[aM,G];C[m.2,bw])]
  J h9:=bP n X a (b+1) (j-a);u[aj s,show u9^(j-a)*th n X a (b+1)=f j b/2 by v[f] at r h2 ⊢;u[r,h2];rg,bJ (by u[abs_div,G];C[E.2,eh])] at h9;I h4 ⟨H.1,by u[h9,abs_div,G];C[E.2,bp]⟩
 J h7:0<a->¬B n X (a-1) b:=λ hp m=>Nat.find_min k (D:a-1<a) ⟨D,λ t hc h6=>by A ht:t=a-1;{u[ht];I m};I F t D h6⟩;p ⟨(a,b),⟨h3,h0,h7⟩,?_⟩;u[cb (a2 z (bR hX (by J:=h3.1;K) b))];J h5:f j l=9^(j-a)*2^(b-l).toNat*f a b:=by v[f] at r ⊢;u[b5 L N,r,show (b-l).toNat=L by K];rg
 I ⟨s,D,by u[show u9^(j-a)*2^(b-l).toNat*|f a b|=|f j l| by u[h5,aM,aM,bc (aC (S:u0<9) _),bc (aC (S:u0<2) _)]];I H.2⟩
def cd (n:V) (X:Z3 n) (j:V) (l:Z):V×Z:=if h:∃ c:V×Z,b7 n X c.1 c.2/\b9 c.1 c.2 (b8 n X c.1 c.2) j l then Classical.choose h else (j,l)
def sz (n:V) (X:Z3 n) (j:V) (l:Z):U:=let c:=cd n X j l;b8 n X c.1 c.2
def ts (n:V) (X:Z3 n) (j:V) (l:Z):V:=((cd n X j l).2-l).toNat
lemma ce (b:N3 X) {j:V} {l:Z} (a:B n X j l):let c:=cd n X j l;b7 n X c.1 c.2/\b9 c.1 c.2 (sz n X j l) j l:=by J h:=cc b a;simpa only [cd,sz,h,↓reduceDIte] using Classical.choose_spec h
lemma cf (r:N3 X) {j0:V} {a:Z} (f:B n X j0 a) {b:V} {l':Z} (k:b9 j0 a (b8 n X j0 a) b l'):B n X b l'/\th n X b l'=9^(b-j0)*2^(a-l').toNat*th n X j0 a:=by
 ob ⟨s,E,m⟩:=(cb (a2 z (bR r (j:=j0) (by J:=f.1;K) a)) b l').mp k;J G:u9^(b-j0)*|th n X j0 a|<=ep:=((bn z (one_le_pow₀ S:u1<=2^(a-l').toNat)).trans_eq br).trans m;J h:b<n/2:=by
  ct F;J t:=bR r (j:=j0) (by J:=f.1;K) a;J l:(1/3:U)<=9^(b-j0)*((3:U)^(n-2*j0))⁻¹:=by u[<- bl,bf S z,oM,show u9^(b-j0)=3^(2*(b-j0)) by u[pow_mul];nn,<- aB];I pR S D
  na[aC (S:u0<9) (b-j0),bw]
 J l:=bP n X j0 a (b-j0);u[aj s,bJ (by u[aM,bc (aC (S:u0<9) _)];C[eh])] at l;J g:=bQ n X b a (a-l').toNat;u[show a-((a-l').toNat:Z)=l' by K,l] at g;J c:th n X b l'=9^(b-j0)*2^(a-l').toNat*th n X j0 a:=by u[g,bJ (by u[aM,aM,bc (aC (S:u0<9) _),bc (aC (S:u0<2) _)];C[eh])];rg
 I ⟨⟨h,by u[c,aM,aM,bc (aC (S:u0<9) _),bc (aC (S:u0<2) _)];I m⟩,c⟩
lemma ch {a g m:V} {b f n:U} (hc:Nat.Coprime a g) (hp:2<=a) (F:|b|<=ep) (hz:ep < |f|) (G:|f|<=1/2) (L:b=sf ((a:U)*f)) (N:(a:U)*n=(g:U)^m*b) (H:n=sf ((g:U)^m*f)):False:=by
 set k:Z:=round ((a:U)*f);J t:(a:U)*f=b+(k:U):=by w[L,sf,k]
 J X:u3<=a:=be hp;J E:k≠0:=λ h0=>by
  u[h0,Int.cast_zero,ai] at t;J:|f|=|b|/a:=by u[show f=b/a by field_simp [show (a:U)≠0 by ln];ln,abs_div,bc (y:u0<a)]
  have:=(di (y:u0<a)).mpr (by na[bp]:|b|<=ep*a);ln
 J j:|k|<(a:Z):=by
  have:|(k:U)|<a:=by u[show (k:U)=a*f-b by ln];have:=abs_sub ((a:U)*f) b;u[aM,bc (y:u0<a)] at this;na[eh]
  ec this
 set r:Z:=round ((g:U)^m*f);J s:(g:U)^m*f-n=r:=by w[H,sf,r]
 J hd:(a:U)*(r:U)=(g:U)^m*(k:U):=by u[<- s,mul_sub,N,show (k:U)=a*f-b by ln];rg
 ob ⟨c,l⟩:=((by ec hc.isCoprime:IsCoprime (a:Z) g).pow_right).dvd_of_dvd_mul_left ⟨r,(by ec hd:(a:Z)*r=(g:Z)^m*k).symm⟩;u[l,abs_mul,abs_of_nonneg (z:(0:Z)<=a)] at j;na[Int.one_le_abs (show c≠0 from λ h=>E (by w[l,h]))]
lemma ci (hX:N3 X) {g:V} {f:Z} (hc:b7 n X g f) {j0 k:V} {l0 l':Z} (s:b9 g f (b8 n X g f) j0 l0) (k4:k<n/2) (k0:¬b9 g f (b8 n X g f) k l') (k6:|(k:Z)-(j0:Z)|<=(D0:Z)) (k5:|l'-l0|<=(D0:Z)):W n X k l':=by
 u[abs_le] at k6 k5;ob ⟨G,k2,k3⟩:=hc;x E:=th n X;J hd:0 < |E g f|:=a2 z (bR hX (j:=g) (by J:=G.1;K) f);ob ⟨k7,hx⟩:=cf hX G s;p ⟨k4,?_⟩;ct h3;pn h3;x F:=E k l';set l:=E g f;J h4:∀ a b c vd:Z,u9^a*u3^b*(u9^c*u3^vd*l)=u9^(a+c)*u3^(b+vd)*l:=λ _ _ _ _=>by u[aY S,aY S];rg
 J h7:∀ {ja jb':V} {vla lb':Z},ja<=jb'->lb'<=vla->jb'-ja<=D0->(vla-lb').toNat<=D0->|E ja vla|<=ep->E jb' lb'=9^(jb'-ja)*2^(vla-lb').toNat*E ja vla:=λ {ja jb' vla lb'} hja hla hdj' hdl' hbv=>by
  J hf:∀ a b:V,a<=D0->b<=D0->|u9^a*2^b*E ja vla|<1/2:=λ a b ha k8=>by u[aM,aM,bc (aC (S:u0<9) _),bc (aC (S:u0<2) _)];I (mL hbv (z:u0<=u9^a*2^b)).trans_lt (b4 ha k8)
  J h1:=bP n X ja vla (jb'-ja);u[aj hja,bJ (by su hf (jb'-ja) 0 hdj' (n0 _))] at h1;J h2:=bQ n X jb' vla (vla-lb').toNat;u[show vla-((vla-lb').toNat:Z)=lb' by K,h1] at h2;v[E];u[h2,bJ (by sa[ap,mul_left_comm,mA]=>hf (jb'-ja) (vla-lb').toNat hdj' hdl')];rg
 x L:=max j0 k;x H:=min l0 l';J h8:F=u9^((k:Z)-(g:Z))*u3^(f-l')*l:=by
  J hr:u9^((L:Z)-(k:Z))*u3^(l'-H)*F=u9^((L:Z)-(g:Z))*u3^(f-H)*l:=by
   J h1:=(h7 (le_max_right _ _) (min_le_right _ _) D D h3).symm.trans (h7 (le_max_left _ _) (min_le_left _ _) D D k7.2);J hb:u9^(L-k)*2^(l'-H).toNat*F=u9^(L-j0)*2^(l0-H).toNat*(u9^(j0-g)*2^(f-l0).toNat*l):=by v[E,F,l,L,H] at h1 ⊢;rwa[hx] at h1
   sr[<- ae u9,<- ae u3] at hb;u[h4] at hb;simpa only [show ((L-k:V):Z)=(L:Z)-(k:Z) by K,show ((l'-H).toNat:Z)=l'-H by K,show ((L-j0:V):Z)+((j0-g:V):Z)=(L:Z)-(g:Z) by J:=s.1;K,show ((l0-H).toNat:Z)+((f-l0).toNat:Z)=f-H by J:=s.2.1;K] using hb
  J h2:=congr_arg (u9^(-((L:Z)-(k:Z)))*u3^(-(l'-H))*·) hr;u[h4,<- mA,show u9^(-((L:Z)-(k:Z)))*u3^(-(l'-H))*(u9^((L:Z)-(k:Z))*u3^(l'-H))=1 by u[mul_mul_mul_comm,<- aY S,<- aY S];simp,oM] at h2;simpa only [show -((L:Z)-(k:Z))+((L:Z)-(g:Z))=(k:Z)-(g:Z) by rg,show -(l'-H)+(f-H)=f-l' by rg] using h2
 J he:∀ {a:U} {vx F:Z} {t:U},a≠0->(1:Z)+vx+F=0->a*(a^vx*(a^F*t))=t:=λ {a vx F t} h0 hs=>by u[show a*(a^vx*(a^F*t))=a^(1:Z)*a^vx*a^F*t by u[zpow_one];rg,<- aY h0,<- aY h0,hs,zpow_zero,oM]
 A h6:k<g
 . J h9:ep < |E (g-1) f|:=by ct h5;pn h5;I k3 D ⟨by J:=G.1;K,h5⟩
   A N:f<l'
   . J hv:=h7 (D:k<=g-1) (D:f<=l') (by J:=s.1;K) (by J:=s.2.1;K) h3
     change E (g-1) f=9^(g-1-k)*2^(l'-f).toNat*F at hv;u[h8,<- ae u9,<- ae u3,h4,show (((g-1-k:V):Z))+((k:Z)-(g:Z)) = -1 by K,show (((l'-f).toNat:Z))+(f-l')=0 by K] at hv;u[hv,show u9^(-1:Z)*u3^(0:Z)*l=l/9 by nn;rg,abs_div,bc (S:u0<9)] at h9;C[G.2,bp]
   . pn N;x m:=(f-l').toNat
     J hs:E (g-1) l'=9^((g-1)-k)*F:=by su h7 (D:k<=g-1) lr (by J:=s.1;K) D h3
     J k9:u9*E (g-1) l'=2^m*l:=by u[hs,h8,mA,<- ae u9,he S D,<- ae,show (m:Z)=f-l' by K]
     I ch (S:Nat.Coprime 9 2) S G.2 h9 (abs_sub_round _) (by J h:=bM n X (g-1) f;rwa[am (D:0<g)] at h) (be k9) (by J h:=bQ n X (g-1) f m;rwa[show f-(m:Z)=l' by K] at h)
 . pn h6;A N:f<l'
   . J h9:ep < |E g (f+1)|:=by ct h5;pn h5;I k2 ⟨G.1,h5⟩
     x vd:=k-g;x r:=(l'-(f+1)).toNat;J hs:E k (f+1)=2^r*F:=by su h7 lr (D:f+1<=l') D (by J:=s.2.1;K) h3
     J ka:u3*E k (f+1)=9^vd*l:=by u[hs,h8,ap (u9^_),mA,<- ae u3,he S D,<- ae,show (vd:Z)=(k:Z)-(g:Z) by K]
     I ch (S:Nat.Coprime 2 9) S G.2 h9 (abs_sub_round _) (by J h:=bO n X g (f+1);rwa[add_sub_cancel_right] at h) (be ka) (by J h:=bP n X g (f+1) vd;rwa[aj h6] at h)
   . pn N;apply k0;u[cb hd]
     J k1:F=9^(k-g)*2^(f-l').toNat*l:=by u[h8,<- ae u9,<- ae u3];congr 2<;>cg<;>K
     I ⟨h6,N,by u[show u9^(k-g)*2^(f-l').toNat*|l|=|F| by u[k1,aM,aM,bc (aC (S:u0<9) _),bc (aC (S:u0<2) _)]];I h3⟩
lemma cj (r:N3 X) {m j2:V} {l l2:Z} (L:B n X m l) (H:B n X j2 l2) (G:cd n X m l≠cd n X j2 l2) {j0:V} {F:Z} (t:b9 (cd n X m l).1 (cd n X m l).2 (sz n X m l) j0 F) (s:b9 (cd n X j2 l2).1 (cd n X j2 l2).2 (sz n X j2 l2) j0 F):False:=by
 J j:=(ce r L).1;J g:=(ce r H).1;x c1:=cd n X m l;x c2:=cd n X j2 l2;let E:=λ f a=>b9 f a (b8 n X f a) j0 F;J N:∀ {f jb:V} {a lb:Z},b7 n X f a->b7 n X jb lb->E f a->E jb lb->a<=lb:=λ {f jb a lb} hca hcb ha hb=>by ct k;pn k;J c:=(cf r hca.1 (ca ha ha.1 lr (l2:=lb+1) (by J:=hb.2.1;K) D)).1;C[c.2,(ci r hcb (ca hb hb.1 lr (l2:=lb) hb.2.1 lr) c.1 (l':=lb+1) (λ h=>by J:=h.2.1;K) (by w[D0]) (by u[add_sub_cancel_left];nn[D0])).2]
 J b:c1.2=c2.2:=le_antisymm (N j g t s) (N g j s t);J hj:∀ {f jb:V} {a:Z},b7 n X f a->b7 n X jb a->E f a->E jb a->f<=jb:=λ {f jb a} hca hcb ha hb=>by ct k;pn k;J c:=(cf r hcb.1 (ca hb (j2:=f-1) D (by J:=ha.1;K) (l2:=a) hb.2.1 lr)).1;C[c.2,(ci r hca (ca ha (j2:=f) lr ha.1 (l2:=a) ha.2.1 lr) c.1 (l':=a) (λ h=>by J:=h.1;K) (by u[show ((f-1:V):Z)-(f:Z)=-1 by K];nn[D0]) (by w[D0])).2]
 I G (Prod.ext (le_antisymm (hj j (b ▸ g) t (b ▸ s)) (hj (b ▸ g) j (b ▸ s) t)) b)
lemma ck {m n:V} (h:m=n) (F:M n->U):q n F=q m (λ a=>F (a∘aa h.symm)):=by subst h;rfl
abbrev tl {k:V} (b:M (k+1)):M k:=λ i=>b i.succ
lemma cm {k:V} (b:V) (a:M k):tl (fc b a)=a:=by ext i;w[tl]
lemma cn {k:V} (b:M (k+1)):b=fc (b 0) (tl b):=by ext i;I Fin.cases rfl (λ _=>rfl) i
def co {a b:V} (c:M (a+b)):M a:=λ i=>c (aT b i)
def dr (r:V) {k:V} (b:M k):M (k-r):=λ i=>b ⟨r+i.1,D⟩
lemma cp (r:V) {k:V} (b:M (k+1)):dr (r+1) b∘aa (au k r).symm=dr r (tl b):=by ext i;Y[Function.comp_apply,dr,tl];cg;ext;simp;K
lemma cq {k:V} (b:M (k+1)):dr 1 b=tl b:=by ext i;Y[dr,tl];cg;ext;simp;K
lemma cr {k:V} (b:M k):dr 0 b=b:=by ext i;Y[dr];cg;ext;simp
lemma cs {a b:V} (c:V) (f:M (a+b)):co ((fc c f:M _)∘aa (succ_add a b))=fc c (co f):=by ext i;cases i using Fin.cases with | zero=>rfl | succ j=>J g:aa (succ_add a b) (aT b j.succ)=(aT b j).succ:=(by ext;rfl);v[co,Function.comp_apply];u[g,cons_succ];rfl
lemma cu:∀ (a b:V) (F:M a->U),q (a+b) (λ c=>F (co c))=q a F
 | 0,b,F=>by u[show (λ c:M (0+b)=>F (co c))=λ _=>F Fin.elim0 by ext;cg;ext i;I i.elim0,a7];rfl
 | a+1,b,F=>by u[ck (succ_add a b).symm];Y[E_pascal];cg;ext vx;cg;sr[cs];I cu a b (λ c=>F (fc vx c))
lemma cv:∀ {m:V} {f g:M m->U},(∀ b,(∀ i,2<=b i)->f b=g b)->q m f=q m g
 | 0,_,_,h=>h Fin.elim0 λ i=>i.elim0
 | m+1,_,_,h=>by Y[E_pascal];cg;ext vx;A c:vx<2;{w[wPascal,c]};cg;I cv λ a j=>h (fc vx a) (Fin.cases (by su (D:2<=vx)) j)
lemma cx {m:V} {f g:M m->U} (j:∃ B,∀ b,|f b|<=B) (h:∃ B,∀ b,|g b|<=B):q m (λ b=>f b-g b)=q m f-q m g:=by ob ⟨k,a⟩:=h;J c:=a6 (-1:U) g;Y[neg_one_mul] at c;simpa only [sub_eq_add_neg,c] using a8 (g:=λ b=>-g b) j ⟨k,λ b=>by sa[abs_neg]=>a b⟩
lemma cy {α:Type*} {m:V} (g:Finset α) (f:α->M m->U) (j:∀ c∈g,∃ B,∀ b,|f c b|<=B):q m (λ b=>∑ c∈g,f c b)=∑ c∈g,q m (f c):=by
 induction g using Finset.induction_on with
 | empty=>su a7 m 0
 | @insert a s n k=>
  sr[sum_insert n];choose B hB using λ c:s=>j c.1 (mem_insert_of_mem c.2);J h:∃ B,∀ b,|∑ c∈s,f c b|<=B:=⟨∑ c∈s.attach,B c,λ b=>(abs_sum_le_sum_abs _ _).trans ((sum_attach s λ c=>|f c b|).symm.trans_le (aE λ c _=>hB c b))⟩;u[a8 (j a (mem_insert_self a s)) h,k λ c l=>j c (mem_insert_of_mem l)]
def O {m:V} (E:M m->Prop):U:=q m (λ b=>if E b then 1 else 0)
lemma PC {m:V} (E:M m->Prop) [∀ b,Decidable (E b)]:O E=q m (λ b=>if E b then 1 else 0):=by uf O;cg;ext b;split_ifs<;>rfl
lemma iB {m:V} (E:M m->Prop):∃ B,∀ b,|I1(E b)|<=B:=⟨1,λ _=>by d<;>nn⟩
lemma cz {m:V} (E:M m->Prop):0<=O E:=a4 λ _=>bi _
lemma cA {m:V} {E F:M m->Prop} (h:∀ b,(∀ i,2<=b i)->E b->F b):O E<=O F:=by u[O,cv (g:=λ b=>I1((∀ i,2<=b i)/\E b)) λ _ c=>by w[c]];I a5 (λ _=>bi _) (λ b=>by sI a h2;{I lr};{I absurd (h b a.1 a.2) h2};{nn};I lr) ⟨1,λ _=>bj _⟩
lemma cB {m:V} (E F:M m->Prop):O (λ b=>E b\/F b)<=O E+O F:=by Y[O];u[<- a8 (iB E) (iB F)];I a5 (λ _=>bi _) (λ b=>by A c:E b<;>A a:F b<;>w[c,a]) ⟨2,λ _=>by d<;>nn⟩
lemma cC {α:Type*} {m:V} (c:Finset α) (E:α->M m->Prop):O (λ b=>∃ a∈c,E a b)<=∑ a∈c,O (E a):=by Y[O];u[<- cy c _ λ a _=>iB (E a)];p a5 (λ _=>bi _) (λ b=>?_) ⟨(c.card:U),λ _=>(aE λ _ _=>bj _:_<=∑ _∈c,u1).trans_eq (by simp)⟩;sI h;{ob ⟨a,g,j⟩:=h;I (by w[j]:u1=I1(E a b)).trans_le (single_le_sum (f:=λ a=>I1(E a b)) (λ _ _=>bi _) g)};I sum_nonneg λ _ _=>bi _
lemma cD (a c:V) (E:M a->Prop):O (λ vv:M (a+c)=>E (co vv))=O E:=cu a c (λ b=>if E b then 1 else 0)
lemma cE {m n:V} (h:m=n) (E:M n->Prop):O E=O (λ vv:M m=>E (vv∘aa h.symm)):=ck h (λ a=>if E a then 1 else 0)
lemma cF {m:V} {B G:M m->Prop} (h:∀ b,(∀ i,2<=b i)->¬B b->G b):1-O B<=O G:=by
 J f:u1<=O G+O B:=by u[<- a7 m 1,O,O,<- a8 (iB G) (iB B),cv (g:=λ b=>I1(∀ i,2<=b i)) λ _ a=>by w[a]];p a5 (λ _=>bi _) (λ b=>?_) ⟨2,λ _=>by d<;>nn⟩;A a:∀ i,2<=b i;{A c:B b;{w[a,c];I bi _};w[a,c,h b a c]};sR[a];d<;>nn
 ln
lemma cG {a b:V} (h:a=b) (c:M b) (r:V):T (c∘aa h) r=T c r:=by subst h;rfl
lemma cH {a b:V} (c:M (a+b)) {r:V} (g:r<=a):T (co c) r=T c r:=by
 J f:(∑ i:Fin b,if (Fin.natAdd a i).1<r then c (Fin.natAdd a i) else 0)=0:=sum_eq_zero λ i _=>by w[Fin.val_natAdd,show ¬a+i.1<r by K]
 u[psum,psum,Fin.sum_univ_add,f,ai];rfl
lemma cI (r t:V) {k:V} (b:M k) (f:r<=k):T b (r+t)=T b r+T (dr r b) t:=by
 J a:r+(k-r)=k:=D;J c:(∑ i:Fin (k-r),if (Fin.natAdd r i).1<r then (b∘aa a) (Fin.natAdd r i) else 0)=0:=sum_eq_zero λ i _=>by w[Fin.val_natAdd]
 u[<- cG a b (r+t),<- cG a b r,psum,psum,Fin.sum_univ_add,Fin.sum_univ_add,c,ai];I congr_arg₂ (·+·) (aI rfl λ i _=>by w[i.2,show i.1<r+t by K]) (aI rfl λ i _=>by Y[dr,Fin.val_natAdd,Function.comp_apply,Nat.add_lt_add_iff_left];d<;>rfl)
lemma cJ {k:V} (b:M k) {c a:V} (h:c<=a):T b c<=T b a:=aE λ _ _=>by d<;>K
lemma cK:∀ {k:V} {b:M k},(∀ i,2<=b i)->∀ {r:V},r<=k->2*r<=T b r
 | 0,_,_,r,f=>by J a:r=0:=D;subst a;w[psum]
 | k+1,b,c,0,_=>by w[psum]
 | k+1,b,c,r+1,f=>by u[cn b,bY];J:=c 0;J:=cK (b:=tl b) (λ i=>c i.succ) (D:r<=k);K
abbrev Wp (n:V) (X:Z3 n) (j:V) (l:Z) {k:V} (b:M k) (r:V):Prop:=W n X (j+r) (l+(T b r:Z))
abbrev Bp (n:V) (X:Z3 n) (j:V) (l:Z) {k:V} (b:M k) (r:V):Prop:=B n X (j+r) (l+(T b r:Z))
abbrev cL (n:V) (X:Z3 n) (j:V) (l:Z) {k:V} (b:M k) (r:V):U:=sz n X (j+r) (l+(T b r:Z))
lemma cO (m N:V) (a:U) (g:1<=m) (j:m<=N) (h:0<=a):O (λ b:M N=>a<=|((T b m:V):U)-4*m|)<=2*e (-(1/64:U)*min (a^2/m) a):=by J f:m+(N-m)=N:=D;u[cE f,show (λ c:Fin (m+(N-m))->V=>a<=|((psum (c∘aa f.symm) m:V):U)-4*m|)=λ c=>a<=|((psum (co c) m:V):U)-4*m| by ext c;u[cH c lr,cG f.symm],cD m (N-m) (λ vu:M m=>a<=|((psum vu m:V):U)-4*m|)];I pascal_chernoff m g a h
lemma cP {m N s:V} {t:U} (a:1<=m) (c:m<=N) (h:(s:U)<=4*m) (g:64*t<=min ((4*(m:U)-s)^2/m) (4*(m:U)-s)):O (λ b:M N=>T b m<=s)<=2*e (-t):=
 ((cA λ b _ f=>by J:((T b m:V):U)<=s:=(be f);C[neg_le_abs (((psum b m:V):U)-4*m)]).trans (cO m N (4*(m:U)-s) a c y)).trans (mL (eL y) S)
lemma cQ {m N s:V} {t:U} (a:1<=m) (c:m<=N) (h:4*(m:U)<=s) (g:64*t<=min (((s:U)-4*m)^2/m) ((s:U)-4*m)):O (λ b:M N=>s<=T b m)<=2*e (-t):=
 ((cA λ b _ f=>by J:(s:U)<=((T b m:V):U):=(be f);C[le_abs_self (((psum b m:V):U)-4*m)]).trans (cO m N ((s:U)-4*m) a c y)).trans (mL (eL y) S)
lemma cR {N:V} (s:V) (b:M N):fh s b<=N:=by uf firstHit;sI h;{I (aZ h).2.1};I lr
abbrev cS {N L:V} (s:V) (b:M (N+L)):M L:=λ i=>b ⟨fh s (co b)+i.1,by J:=cR s (co b);K⟩
lemma cT {N s:V} (m:s+1<=N) {b:M N} (h:∀ i,2<=b i):1<=fh s b/\fh s b<=N/\s<T b (fh s b)/\T b (fh s b-1)<=s:=by
 J a:∃ r,1<=r/\r<=N/\s<T b r:=⟨N,D,lr,by J:=cK h lr;K⟩;J c:fh s b=Nat.find a:=by w[firstHit,a]
 ob ⟨l,k,j⟩:=aZ a;p ⟨c ▸ l,c ▸ k,c ▸ j,?_⟩;u[c];A f:Nat.find a=1;{u[f];w[psum]};J g:=Nat.find_min a (D:Nat.find a-1<Nat.find a);pn g;I g D D
lemma cU {N L s m:V} (c:1<=m) (a:m<=N) {b:M (N+L)} (g:s<T b m):fh s (co b:M N)<=m:=by
 J h:s<T (co b:M N) m:=by u[cH b a];I g
 J f:∃ t,1<=t/\t<=N/\s<T (co b:M N) t:=⟨m,c,a,h⟩;sa[firstHit,f]=>Nat.find_min' f ⟨c,a,h⟩
def cV:V->∀ {N:V},M N->V
 | _,0,_=>0
 | b,_+1,a=>if b<=a 0 then 1 else cV (b-a 0) (tl a)+1
lemma cW:∀ {N:V} (b:V) (a:M N),(1<=N->1<=cV b a)/\cV b a<=N
 | 0,_,_=>⟨λ h=>D,lr⟩
 | N+1,b,a=>by Y[cV];d;{I ⟨λ _=>lr,D⟩};J:=cW (b-a 0) (tl a);I ⟨λ _=>D,D⟩
lemma cX:∀ {N s:V},s+1<=N->∀ {a:M N},(∀ i,2<=a i)->fh s a=cV (s+1) a
 | 0,_,j,_,_=>D
 | N+1,s,j,a,f=>by
  J c:=cn a;Y[cV];sI h0
  . ob ⟨h1,_,_,h4⟩:=cT j f;J m:s<T a 1:=by u[c,bY,bX];K
    ct n;J:=cJ a (D:1<=fh s a-1);K
  . J E:=f 0;J b:∀ i,2<=tl a i:=λ i=>f i.succ
    u[show s+1-a 0=(s-a 0)+1 by K,<- cX (D:s-a 0+1<=N) b];ob ⟨X,_,k,G⟩:=cT j f;ob ⟨L,_,H,F⟩:=cT (D:s-a 0+1<=N) b;J t:1<fh s a:=by ct r;J l:fh s a=1:=D;u[l,c,bY,bX] at k;K
    J h1:fh s a<=fh (s-a 0) (tl a)+1:=by ct h;pn h;J:=cJ a (D:fh (s-a 0) (tl a)+1<=fh s a-1);J g:T a (fh (s-a 0) (tl a)+1)=a 0+T (tl a) (fh (s-a 0) (tl a)):=(by u[<- bY (a 0) (tl a),<- c]);K
    J h2:fh (s-a 0) (tl a)+1<=fh s a:=by ct h;pn h;J:=cJ (tl a) (D:fh s a-1<=fh (s-a 0) (tl a)-1);J g:T a (fh s a)=a 0+T (tl a) (fh s a-1):=(by u[<- bY (a 0) (tl a),<- c,am (D:1<=fh s a)]);K
    K
def hF (N L a:V) (g:V->M L->U) (b:M (N+L)):U:=g (cV a (co b)) (λ i:Fin L=>b ⟨cV a (co b)+i.1,by J:=(cW a (co b)).2;K⟩)
lemma cY (L:V) (g:V->M L->U) (t:∃ B,∀ r vw,|g r vw|<=B):∀ (N b:V),q (N+L) (hF N L b g)=∑ r∈range (N+1),O (λ a:M N=>cV b a=r)*q L (g r)
 | 0,b=>by u[ck (Nat.zero_add L).symm,range_one,sum_singleton];sR[O,E_pascal,cV,oM];cg;ext c;w[hF,cV]
 | N+1,b=>by
  ob ⟨B,H⟩:=t;J k:=succ_add N L;u[ck k.symm];J j:(∑ r∈range (N+2),O (λ a:M (N+1)=>cV b a=r)*q L (g r))=∑' vx:V,wP vx*∑ r∈range (N+2),O (λ c:M N=>cV b (fc vx c)=r)*q L (g r):=by
   J F:=cy (m:=1) (range (N+2)) (λ r G=>O (λ c:M N=>cV b (fc (G 0) c)=r)*q L (g r))
    (λ r _=>⟨|q L (g r)|,λ _=>by u[aM,abs_of_nonneg (cz _)];I a9 (abs_nonneg _) (by uf O;I (a5 (λ _=>bi _) (λ _=>bj _) ⟨1,λ _=>lr⟩).trans_eq (a7 N 1):O _<=1)⟩)
   Y[E_pascal,aG] at F;I (aI rfl λ r _=>by sr[O,E_pascal,<- mA];u[aO]).trans F.symm
  u[j];Y[E_pascal];cg;ext vx;cg;A f:b<=vx
  . J E:(λ c:M (N+L)=>hF (N+1) L b g ((fc vx c:M _)∘aa k))=λ c=>g 1 (λ i:Fin L=>c ⟨i.1,D⟩):=by
     ext c;sR[hF,cs,cV,aG,cm,f];cg;ext i;J s:aa k ⟨1+i.1,D⟩=(⟨i.1,D⟩:Fin (N+L)).succ:=by ext;dsimp;K
     change (fc vx c:M _) _=_;u[s,cons_succ]
    u[E,ck (Nat.add_comm L N),show (λ c:M (L+N)=>g 1 (λ i:Fin L=>(c∘aa (Nat.add_comm L N).symm) ⟨i.1,D⟩))=λ c=>g 1 (co c) by ext c;rfl,cu L N (g 1),aQ 1]
    . w[O,cV,f,a7]
    . intro r _ l;w[O,cV,f,l.symm,a7]
    . intro h;I absurd (mem_range.mpr D) h
  . J E:(λ c:M (N+L)=>hF (N+1) L b g ((fc vx c:M _)∘aa k))=hF N L (b-vx) (λ r=>g (r+1)):=by
     ext c;sR[hF,cs,cV,aG,cm,f];cg;ext i;x r:=cV (b-vx) (co c);J s:aa k ⟨r+1+i.1,by J:=(cW (b-vx) (co c)).2;K⟩=(⟨r+i.1,by J:=(cW (b-vx) (co c)).2;K⟩:Fin (N+L)).succ:=by ext;dsimp;K
     change (fc vx c:M _) _=_;u[s,cons_succ]
    u[E,cY L (λ r=>g (r+1)) ⟨B,λ r=>H (r+1)⟩ N (b-vx),sum_range_succ' (n:=N+1),show (O λ c:M N=>cV b (fc vx c)=0)=0 by uf O;w[cV,f,a7],zero_mul,ai];I aI rfl λ r _=>by u[show (O λ c:M N=>cV b (fc vx c)=r+1)=O λ c=>cV (b-vx) c=r by uf O;cg;ext c;w[cV,f,cm]]
def o:V->V->∀ {k:V},M k->V
 | _,_,0,_=>1
 | c,a,_+1,b=>if b 0=3/\a<=3 then (if c=0 then 1 else o (c-1) 0 (tl b)+1) else o c (a-b 0) (tl b)+1
lemma cZ:∀ {k:V} (c a:V) (b:M k),0<o c a b/\o c a b<=k+1
 | 0,_,_,_=>⟨Nat.zero_lt_one,lr⟩
 | k+1,c,a,b=>by Y[o];d;{I ⟨Nat.zero_lt_one,D⟩};{J:=cZ (c-1) 0 (tl b);K};J:=cZ c (a-b 0) (tl b);K
lemma c4 {a b:V} (h:a=b) (g c:V) (f:M b):o g c f=o g c (f∘aa h):=by subst h;rfl
lemma c5 (c a r:V) {k:V} (b:M (k+1)):o c a (dr (r+1) b)=o c a (dr r (tl b)):=by u[c4 (au k r).symm c a (dr (r+1) b),cp]
lemma c6:∀ {k:V} (a c b:V) (f:M k),a<=c->o a b f<=o c b f
 | 0,_,_,_,_,_=>by w[o]
 | k+1,a,c,b,f,h=>by
  Y[o];A g:f 0=3/\b<=3
  . u[iP g,iP g];d;{I lr};{J:=(cZ (c-1) 0 (tl f)).1;K};{K};J:=c6 (a-1) (c-1) 0 (tl f) D;K
  . u[iN g,iN g];J:=c6 a c (b-f 0) (tl f) h;K
lemma c7:∀ {k:V} (a:V) (b:M k),o 0 a b<=o (a/3) 0 b
 | 0,_,_=>by w[o]
 | k+1,a,b=>by
  sR[o,n0,and_true];A f:b 0=3
  . sR[f,true_and];A c:a<=3
    . sR[c];d;{I lr};J:=(cZ (a/3-1) 0 (tl b)).1;K
    . sR[c,show a/3≠0 by K];J:=c7 (a-3) (tl b);u[show a/3-1=(a-3)/3 by K];K
  . sR[f,false_and,Nat.zero_sub];J:=c7 (a-b 0) (tl b);J:=c6 ((a-b 0)/3) (a/3) 0 (tl b) (Nat.div_le_div_right (Nat.sub_le _ _));K
lemma c8:∀ {a c:V} (g b:V) (f:M (a+c)),(o g b (co f)<=a->o g b f=o g b (co f))/\(o g b f<=a->o g b (co f)=o g b f)
 | 0,c,g,b,f=>⟨λ h=>by J:=(cZ g b (co f)).1;K,λ h=>by J:=(cZ g b f).1;K⟩
 | a+1,c,g,b,f=>by
  let j:M ((a+c)+1):=f∘aa (succ_add a c).symm;J n:j 0=f (aT c 0):=a3 f (Fin.ext (by simp));J m:co f 0=f (aT c 0):=rfl;J l:tl (co f)=co (tl j):=funext λ i=>a3 f (Fin.ext (by w[Fin.val_succ]));u[c4 (succ_add a c).symm g b f];change (o g b (co f)<=a+1->o g b j=o g b (co f))/\(o g b j<=a+1->o g b (co f)=o g b j);Y[o,n,m,l];d
  . I ⟨λ _=>rfl,λ _=>rfl⟩
  . J k:=c8 (g-1) 0 (tl j);I ⟨λ h=>by u[k.1 D],λ h=>by u[k.2 D]⟩
  . J k:=c8 g (b-f (aT c 0)) (tl j);I ⟨λ h=>by u[k.1 D],λ h=>by u[k.2 D]⟩
lemma c9:∀ {k:V} (c a:V) (b:M k) (h:o c a b<=k),a<=T b (o c a b)/\b ⟨o c a b-1,by J:=(cZ c a b).1;K⟩=3
 | 0,_,_,_,h=>by w[o] at h
 | k+1,c,a,b,h=>by
  J l:=cn b;Y[o] at h ⊢;split_ifs at h ⊢ with h1
  . I ⟨by J f:T b 1=b 0:=(by u[a3 (λ m=>T m 1) l,bY,bX,ai]);K,h1.1⟩
  . J g:=c9 (c-1) 0 (tl b) D;J j:=(cZ (c-1) 0 (tl b)).1;I ⟨by J f:T b (o (c-1) 0 (tl b)+1)=b 0+T (tl b) (o (c-1) 0 (tl b)):=(by u[<- bY (b 0) (tl b),<- l]);K,by sa[tl,am j]=>g.2⟩
  . J g:=c9 c (a-b 0) (tl b) D;J j:=(cZ c (a-b 0) (tl b)).1;I ⟨by J f:T b (o c (a-b 0) (tl b)+1)=b 0+T (tl b) (o c (a-b 0) (tl b)):=(by u[<- bY (b 0) (tl b),<- l]);K,by sa[tl,am j]=>g.2⟩
lemma da:∀ {k:V} (m a s:V) (b:M k),m<=k->T b m<=s->o a (s+1) b=m+o a (s+1-T b m) (dr m b)
 | _,0,_,_,_,_,_=>by w[psum,cr]
 | 0,m+1,_,_,_,h,_=>D
 | k+1,m+1,a,s,b,h,f=>by
  J j:=cn b;J g:T b (m+1)=b 0+T (tl b) m:=by (conv_lhs=>rw[j]);u[bY]
  J c:b 0+T (tl b) m<=s:=D;sR[o,show ¬(b 0=3/\s+1<=3) by K];u[show s+1-b 0=(s-b 0)+1 by K,da m a (s-b 0) _ D D,show (s-b 0)+1-psum (tl b) m=s+1-psum b (m+1) by K,<- c5];K
lemma db {N L s:V} (hN:s+1<=N) (a:V) {b:M (N+L)} (X:∀ i,2<=b i):
    let r:=fh s (co b);o a (s+1) b=if b ⟨r-1,by J:=cR s (co b);K⟩=3 then (if a=0 then r else r+o (a-1) 0 (dr r b)) else r+o a 0 (dr r b):=by
 v;x r:=fh s (co b);ob ⟨E,k,H,F⟩:=cT (b:=co b) hN λ i=>X (aT L i);J j:=da (r-1) a s b D (by rwa[<- cH b (D:r-1<=N)]);J l:((N+L)-r)+1=(N+L)-(r-1):=D;J g:T b r=T b (r-1)+b ⟨r-1,D⟩:=by J t:=cI (r-1) 1 b D;u[show (r-1)+1=r by K] at t;u[t];cg;u[psum,aQ ⟨0,D⟩];{w[dr]};{intro i _ G;u[iN λ h=>G (Fin.ext (by dsimp;K))]};intro h;I absurd (mem_univ _) h
 J m:s<T b r:=by rwa[<- cH b k]
 u[j,c4 l a _ (dr (r-1) b)];J f:(dr (r-1) b∘aa l) 0=b ⟨r-1,D⟩:=by w[dr]
 J c:tl (dr (r-1) b∘aa l)=dr r b:=by ext i;Y[tl,dr,Function.comp_apply];cg;ext;simp;K
 Y[o,f,c,show (s+1-psum b (r-1))-b ⟨r-1,D⟩=0 by K];A n:b ⟨r-1,D⟩=3
 . u[iP (by K:b ⟨r-1,D⟩=3/\s+1-psum b (r-1)<=3),iP n];v[r];d<;>K
 . u[iN (by K:¬(b ⟨r-1,D⟩=3/\s+1-psum b (r-1)<=3)),iN n];v[r];K
lemma dc:∀ {k:V} (a:V) (b:M k),o 0 a b<=k->∃ c:V,c<=a/3/\o 0 a b=o c 0 b
 | 0,_,_,h=>by w[o] at h
 | k+1,a,b,h=>by
  Y[o] at h ⊢;A g:b 0=3
  . A j:a<=3;{I ⟨0,n0 _,by w[g,j]⟩}
    sR[g,j,and_false] at h ⊢;ob ⟨c,l,f⟩:=dc (a-3) (tl b) D;I ⟨c+1,D,by w[f]⟩
  . sR[g,false_and] at h ⊢;ob ⟨c,l,f⟩:=dc (a-b 0) (tl b) D;I ⟨c,D,by w[f]⟩
lemma dd:∀ {k:V} (a c:V) (b:M k),o a 0 b<=k->o (a+1+c) 0 b=o a 0 b+o c 0 (dr (o a 0 b) b)
 | 0,_,_,_,h=>by w[o] at h
 | k+1,a,c,b,h=>by
  A f:b 0=3
  . cases a with
    | zero=>J j:o 0 0 b=1:=(by w[o,f]);J g:o (0+1+c) 0 b=o c 0 (tl b)+1:=(by w[o,f]);u[j,g,cq];K
    | succ a=>J j:o (a+1) 0 b=o a 0 (tl b)+1:=(by w[o,f]);J g:o (a+1+1+c) 0 b=o (a+1+c) 0 (tl b)+1:=(by w[o,f,show a+1+1+c-1=a+1+c by K]);u[j] at h ⊢;u[g,dd a c _ D,c5];K
  . J j:o a 0 b=o a 0 (tl b)+1:=(by w[o,f]);J g:o (a+1+c) 0 b=o (a+1+c) 0 (tl b)+1:=(by w[o,f]);u[j] at h ⊢;u[g,dd a c _ D,c5];K
lemma de:∀ {k:V} (a c:V) (b:M k),o 0 a b<=k->o (c+1) a b=o 0 a b+o c 0 (dr (o 0 a b) b)
 | 0,_,_,_,h=>by w[o] at h
 | k+1,a,c,b,h=>by
  A f:b 0=3/\a<=3
  . J j:o 0 a b=1:=(by w[o,f]);J g:o (c+1) a b=o c 0 (tl b)+1:=(by w[o,f]);u[j,g,cq];K
  . J j:o 0 a b=o 0 (a-b 0) (tl b)+1:=(by w[o,f]);J g:o (c+1) a b=o (c+1) (a-b 0) (tl b)+1:=(by w[o,f]);u[j] at h ⊢;u[g,de (a-b 0) c _ D,c5];K
def pp (n:V) (X:Z3 n):∀ {k:V},V->Z->M k->V->U
 | _,_,_,_,0=>1
 | 0,_,_,_,_=>1
 | _+1,j0,l,b,r+1=>(if 0<r/\b 0=3/\W n X j0 (l+3) then e (-dl) else 1)*pp n X (j0+1) (l+(b 0:Z)) (tl b) r
lemma df (n:V) (X:Z3 n):∀ {k:V} (j0:V) (l:Z) (b:M k) (r:V),0<=pp n X j0 l b r/\pp n X j0 l b r<=1
 | _,_,_,_,0=>⟨by nn[pp],by nn[pp]⟩
 | 0,_,_,_,_+1=>⟨by nn[pp],by nn[pp]⟩
 | _+1,j0,l,b,r+1=>by J h:=df n X (j0+1) (l+(b 0:Z)) (tl b) r;u[pp];I ⟨mn (by d<;>po) h.1,(a9 h.1 (bs _)).trans h.2⟩
lemma dg:∀ {k:V} (j:V) (l:Z) (b:M k) (g a:V),o (g+1) a b<=k->pp n X (j+1) l b (o (g+1) a b)<=e (-dl)^((range (g+1)).filter λ f=>Wp n X j l b (o f a b)).card
 | 0,_,_,b,g,a,h=>by J:=(cZ (g+1) a b).1;K
 | k+1,j,l,b,g,a,h=>by
  J L:=cn b;x c:=tl b;A s:b 0=3/\a<=3
  . J E:o (g+1) a b=o g 0 c+1:=by w[o,s,c]
    J t:o 0 a b=1:=by w[o,s]
    J F:T b 1=3:=by u[L,bY,bX,s.1]
    u[E,pp];Y[(cZ g 0 c).1,s.1,true_and];cases g with
    | zero=>
      u[show ((range (0+1)).filter λ f=>Wp n X j l b (o f a b)).card=if W n X (j+1) (l+3) then 1 else 0 by u[aL,range_one,av,sum_singleton];w[Wp,t,F]];Y[aD];A G:W n X (j+1) (l+3);{u[iP G,iP G,pow_one];I ba (eP _) (df n X _ _ c _).2};u[iN G,iN G,pow_zero,oM];I (df n X _ _ c _).2
    | succ g=>
      J r:((range (g+2)).filter λ f=>Wp n X j l b (o f a b)).card=(if W n X (j+1) (l+3) then 1 else 0)+((range (g+1)).filter λ f=>Wp n X (j+1) (l+3) c (o f 0 c)).card:=by u[av,av,sum_range_succ',add_comm];Y[Wp,t,F,aD];I a3 (_+·) (aI rfl λ f _=>by x m:=o f 0 c;J N:o (f+1) a b=m+1:=(by w[o,s,c,m]);J H:T b (m+1)=3+T c m:=(by u[<- s.1,<- bY (b 0) c,<- L]);Y[N,H,ah,aD,show j+(m+1)=j+1+m by K,show l+(3+(psum c m:Z))=l+3+(psum c m:Z) by rg])
      u[r,pow_add,show e (-dl)^(if W n X (j+1) (l+3) then 1 else 0)=if W n X (j+1) (l+3) then e (-dl) else 1 by d<;>simp,aD];I mL (dg (j+1) (l+3) c g 0 D) (by d<;>po)
  . J E:∀ f,o f a b=o f (a-b 0) c+1:=λ f=>by w[o,s,c]
    u[E (g+1),pp];J r:((range (g+1)).filter λ f=>Wp n X j l b (o f a b)).card=((range (g+1)).filter λ f=>Wp n X (j+1) (l+(b 0:Z)) c (o f (a-b 0) c)).card:=
     a3 Finset.card (Finset.ext λ f=>by x m:=o f (a-b 0) c;Y[Wp,aH];u[E f,show psum b (m+1)=b 0+psum c m by (conv_lhs=>rw[L]);u[bY],ah,show j+(m+1)=j+1+m by K,show l+((b 0:Z)+(psum c m:Z))=l+(b 0:Z)+(psum c m:Z) by rg])
    u[r];I (a9 (df n X _ _ c _).1 (bs _)).trans (dg (j+1) (l+(b 0:Z)) c g (a-b 0) (by J:=E (g+1);K))
theorem dh (n:V) (X:Z3 n):∀ (k j0:V) (l:Z) (g c:V),j0+k=n/2->R n X k j0 l=q k (λ b=>pp n X j0 l b (o g c b)*Q n X (j0+o g c b-1) (l+(T b (o g c b):Z)))
 | 0,j0,l,g,c,r=>by w[R,E_pascal,o,pp,bW n X (D:n/2<=j0)]
 | k+1,j0,l,g,c,r=>by
  Y[R,E_pascal];cg;ext vx;A j:vx=3/\c<=3/\g=0
  . rcases j with ⟨rfl,t,rfl⟩
    sr[show ∀ f:M k,o 0 c (fc 3 f)=1 from λ _=>by w[o,t],show ∀ f:M k,pp n X j0 l (fc 3 f) 1=1 from λ _=>by w[pp],show ∀ f:M k,psum (fc 3 f) 1=3 from λ _=>by u[bY,bX,ai],oM,ao];u[a7,Q,show n/2-1-j0=k by K];w[mA]
  . x h:=if vx=3/\c<=3 then g-1 else g;x a:=if vx=3/\c<=3 then 0 else c-vx
    J s:∀ f:M k,o g c (fc vx f)=o h a f+1:=λ f=>by Y[o,aG,cm];A m:vx=3/\c<=3;{w[m,show g≠0 by intro E;I j ⟨m.1,m.2,E⟩,h,a]};w[m,h,a]
    sr[s,pp,aG,cm,bY,ah,show ∀ f:M k,0<o h a f from λ f=>(cZ h a f).1,true_and,show ∀ f:M k,j0+(o h a f+1)-1=(j0+1)+o h a f-1 by intro _;K,show ∀ f:M k,l+((vx:Z)+(psum f (o h a f):Z))=(l+(vx:Z))+(psum f (o h a f):Z) by intro _;rg,mA];u[a6,<- dh n X k (j0+1) (l+(vx:Z)) h a D]
lemma dj (G:∀ k':V,V->V->M k'->U) {a b:V} (h:a=b) (r f:V) (c:M b):G a r f (c∘aa h)=G b r f c:=by subst h;rfl
lemma dk (G:∀ k':V,V->V->M k'->U) (r c b:V) {k:V} (a:M k):G (k+1-(r+1)) (r+1) c (dr (r+1) (fc b a))=G (k-r) (r+1) c (dr r a):=by
 J g:dr (r+1) (fc b a)=dr r a∘aa (au k r):=by ext i;Y[dr];J f:(⟨r+1+i.1,by J:=i.2;K⟩:Fin (k+1))=(⟨r+i.1,by J:=i.2;K⟩:Fin k).succ:=(by ext;dsimp;K);change (fc b a:M _) ⟨r+1+i.1,_⟩=a ⟨r+i.1,_⟩;u[f,cons_succ]
 u[g];I dj G (au k r) (r+1) c (dr r a)
lemma dm (G:∀ k':V,V->V->M k'->U) {a b:V} (h:a=b) (r c:V):q a (G a r c)=q b (G b r c):=by subst h;rfl
lemma dn:∀ (k a:V) (G:∀ g:V,V->V->M g->U),
    q k (λ b=>if o 0 a b<=k then G (k-o 0 a b) (o 0 a b) (T b (o 0 a b)) (dr (o 0 a b) b) else 0)=
    q k (λ b=>if o 0 a b<=k then q (k-o 0 a b) (G (k-o 0 a b) (o 0 a b) (T b (o 0 a b))) else 0)
 | 0,_,_=>by w[E_pascal,o]
 | k+1,a,G=>by
  Y[E_pascal];cg;ext vx;cg;A j:vx=3/\a<=3
  . J f:∀ c:M k,o 0 a (fc vx c)=1:=λ _=>by w[o,j]
    u[show (λ c:M k=>if o 0 a (fc vx c)<=k+1 then G (k+1-o 0 a (fc vx c)) (o 0 a (fc vx c)) (T (fc vx c) (o 0 a (fc vx c))) (dr (o 0 a (fc vx c)) (fc vx c)) else 0)=G k 1 vx by ext c;u[f c,iP (D:1<=k+1),bY,bX,ai,cq,cm];rfl,show (λ c:M k=>if o 0 a (fc vx c)<=k+1 then q (k+1-o 0 a (fc vx c)) (G (k+1-o 0 a (fc vx c)) (o 0 a (fc vx c)) (T (fc vx c) (o 0 a (fc vx c)))) else 0)=λ _=>q k (G k 1 vx) by ext c;u[f c,iP (D:1<=k+1),bY,bX,ai];rfl,a7]
  . J h:∀ c:M k,o 0 a (fc vx c)=o 0 (a-vx) c+1:=λ _=>by w[o,j,cm]
    u[show (λ c:M k=>if o 0 a (fc vx c)<=k+1 then G (k+1-o 0 a (fc vx c)) (o 0 a (fc vx c)) (T (fc vx c) (o 0 a (fc vx c))) (dr (o 0 a (fc vx c)) (fc vx c)) else 0)=λ c=>if o 0 (a-vx) c<=k then G (k-o 0 (a-vx) c) (o 0 (a-vx) c+1) (vx+T c (o 0 (a-vx) c)) (dr (o 0 (a-vx) c) c) else 0 by ext c;u[h c,bY];Y[ak,dk],show (λ c:M k=>if o 0 a (fc vx c)<=k+1 then q (k+1-o 0 a (fc vx c)) (G (k+1-o 0 a (fc vx c)) (o 0 a (fc vx c)) (T (fc vx c) (o 0 a (fc vx c)))) else 0)=λ c=>if o 0 (a-vx) c<=k then q (k-o 0 (a-vx) c) (G (k-o 0 (a-vx) c) (o 0 (a-vx) c+1) (vx+T c (o 0 (a-vx) c))) else 0 by ext c;u[h c,bY];Y[ak,dm G (au k _)]];I dn k (a-vx) λ g r s=>G g (r+1) (vx+s)
lemma dp {c:U} (L:0<=c) (h7:c<=1/10):∀ (k a:V),q k (λ b=>e (c*(o 0 a b:U)))<=e (c*(((a+1)/2:V):U))*e (20*c):=by
 J h4:=bv L y;J r:0<4-3*e c:=y;J H:=aX L;x h:=e c/(4-3*e c);J G:e c<=h:=(bd r).mpr (ba (eP c) y);J h3:1<=h:=H.trans G;J h2:h<=e (20*c):=((di r).mpr (by na[H]):h<=1+20*c).trans (by C[bm (20*c)]);J X:e c/4+3*(e c*h)/4=h:=by J h0:h*(4-3*e c)=e c:=div_mul_cancel₀ _ r.ne';C[show 4*h-3*(e c*h)=h*(4-3*e c) by rg]
 suffices ∀ (k a:V),q k (λ b=>e (c*(o 0 a b:U)))<=e (c*(((a+1)/2:V):U))*h from λ k a=>(this k a).trans (mL h2 (eP _));intro k;induction k with
 | zero=>intro a;Y[E_pascal,o,cast_one,mO];I (oM _).symm.trans_le (mM (aX z) G (eP c) (eP _))
 | succ k ih=>
  intro a;Y[E_pascal];x n:=e (c*(((a+1)/2:V):U))*h;J E:∀ s,q k (λ j=>e (c*((o 0 s j:U)+1)))<=e c*(e (c*(((s+1)/2:V):U))*h):=λ s=>by u[show (λ j:M k=>e (c*((o 0 s j:U)+1)))=λ j=>e c*e (c*(o 0 s j:U)) by ext j;u[<- eA];cg;rg,a6];I mL (ih s) (eP c)
  J F:∀ f,0<=wP f*q k (λ j=>e (c*(o 0 a (fc f j):U))):=λ f=>mn (bz f) (a4 λ _=>eP _);A N:a=0
  . subst N;set g:V->U:=λ f=>wP f*(if f=3 then e c else e c*h)
    J l:∀ f,wP f*q k (λ j=>e (c*(o 0 0 (fc f j):U)))<=g f:=λ f=>mL (by Y[o,aG,cm,n0,and_true,Nat.zero_sub];A t:f=3;{subst t;w[a7]};sR[t,ah,cast_one];su E 0) (bz f);J m:Summable g:=bo (bE.mul_right (e c*h)) (λ f=>by dsimp[g];d;{I mn (bz f) (eP _)};I mn (bz f) (mn (eP _) (y:0<=h))) λ f=>by dsimp[g];d;{I mL (bn (eP c) h3) (bz f)};I lr
    I ((bo m F l).tsum_le_tsum l m).trans_eq (by v[g,n];u[bF,X];norm_num)
  . J l:∀ f,wP f*q k (λ j=>e (c*(o 0 a (fc f j):U)))<=wP f*n:=λ f=>by
     A hx:f<2;{w[wPascal,hx]};p mL ?_ (bz f);J h6:u1<=(((a+1)/2:V):U):=be (D:1<=(a+1)/2);J h5:(((a-f+1)/2+1:V):U)<=(((a+1)/2:V):U):=be (D:(a-f+1)/2+1<=(a+1)/2);Y[o,aG,cm];A h1:f=3/\a<=3
     . sR[iP h1,cast_one,mO,a7,n];na[eL (bnl:c<=c*(((a+1)/2:V):U)),ax c]
     . Y[iN h1,ah,cast_one];p (E (a-f)).trans ?_
       u[<- mA,<- eA,show c+c*(((a-f+1)/2:V):U)=c*(((a-f+1)/2+1:V):U) by pc;rg];I mR (eL bnl) z
    J m:=bE.mul_right n;I ((bo m F l).tsum_le_tsum l m).trans_eq (by u[aO,bB,oM])
def c3 {L:V} (a:M L):V:=(univ.filter λ i:Fin L=>a i=3).card
lemma dq:∀ {L:V} (b:V) (a:M L),o b 0 a<=L↔b+1<=c3 a
 | 0,_,_=>by w[o,c3]
 | L+1,b,a=>by
  J f:c3 a=(if a 0=3 then 1 else 0)+c3 (tl a):=by u[c3,c3,av,av,az]
  Y[o,n0,and_true,f];A c:a 0=3
  . sR[c];cases b with | zero=>simp | succ b=>sR[add_eq_zero_iff,one_ne_zero,and_false,ao,ak,dq];K
  . sR[c,aL,ak,Nat.zero_sub];I dq b _
lemma ds:∀ L:V,q L (λ c=>(u3⁻¹)^c3 c)=(7/8:U)^L
 | 0=>by w[E_pascal,c3]
 | L+1=>by
  Y[E_pascal];J f:∀ a,q L (λ b=>(u3⁻¹)^c3 (fc a b))=(if a=3 then u3⁻¹ else 1)*(7/8:U)^L:=λ a=>by sr[show ∀ b:M L,(u3⁻¹)^c3 (fc a b)=(if a=3 then u3⁻¹ else 1)*(u3⁻¹)^c3 b from λ b=>by u[show c3 (fc a b)=(if a=3 then 1 else 0)+c3 b by u[c3,c3,av,av,az];Y[aG,cons_succ],pow_add];d<;>simp];u[a6,ds L]
  sr[f,<- mA,aO,bF];nn;u[pow_succ']
lemma dt (N s L:V) (k:s+1<=N) (E:M L->Prop):O (λ b:M (N+L)=>E (cS s b))=O E:=by u[O,cv (g:=hF N L (s+1) (λ _ c=>I1(E c))) (λ b j=>by Y[hF,cS,<- cX k (a:=co b) λ i=>j (aT L i)]),cY L _ ⟨1,λ _ _=>by d<;>nn⟩ N (s+1),<- sum_mul,show (∑ r∈range (N+1),O λ a:M N=>cV (s+1) a=r)=q N (λ a=>∑ r∈range (N+1),I1(cV (s+1) a=r)) from (cy _ _ λ _ _=>iB _).symm];Y[show ∀ a:M N,(∑ r∈range (N+1),I1(cV (s+1) a=r))=1 from λ a=>by u[aQ (cV (s+1) a)];{simp};{intro r _ f;w[f.symm]};intro h;I absurd (mem_range.mpr (by J:=(cW (s+1) a).2;K)) h,a7,oM];rfl
lemma du (N s L a:V) (H:s+1<=N):O (λ b:M (N+L)=>fh s (co b)+L<o a (s+1) b)<=e ((a:U)-((L/8:V):U)):=by
 J h1:=cA (E:=λ b:M (N+L)=>fh s (co b)+L<o a (s+1) b) (F:=λ b=>L<o a 0 (cS s b)) λ b hb f=>by
  ct k;pn k;set r:=fh s (co b) with hr;J h0:=cR s (co b);J G:L+(N-r)=(N+L)-r:=D;let X:=dr r b∘aa G;J m:∀ c,c<=a->o c 0 (dr r b)<=L:=λ c m=>by J g:o c 0 (cS s b)<=L:=(dq c _).mpr (by J:=(dq a _).mp k;K);u[c4 G c 0 (dr r b),(c8 c 0 X).1 g];I g
  v[r] at f m;u[db H a hb] at f;split_ifs at f;{K};{J:=m (a-1) D;K};J:=m a lr;K
 J h2:O (λ l:M L=>L<o a 0 l)<=2^a*(7/8:U)^L:=by u[O,<- ds L,<- a6];p a5 (λ _=>bi _) (λ l=>?_) ⟨2^a,λ _=>ba z (pow_le_one₀ S S)⟩;sI h;{J j:=not_le.mpr h;u[dq] at j;I (by u[<- mul_pow];nn:u1=2^a*(u3⁻¹)^a).trans_le (mL (pow_le_pow_of_le_one S S D) z)};po
 J n:(7/8:U)^8<=e (-1):=by u[aK];I (le_inv_comm₀ (S:u0<(7/8:U)^8) (ax 1)).mpr (by C[aU]:e 1<=((7/8:U)^8)⁻¹)
 J t:u3^a<=e (a:U):=by cases a with | zero=>simp | succ a=>I bb (bt (a+1) D)
 J hL:(7/8:U)^L<=e (-((L/8:V):U)):=(pow_le_pow_of_le_one S S (D:8*(L/8)<=L)).trans (by u[pow_mul];I (pL z n _).trans_eq (by u[<- ag];ring_nf));I (h1.trans ((dt N s L H (λ l:M L=>L<o a 0 l)).trans_le h2)).trans ((mM t hL z z).trans_eq (by u[<- eA];ring_nf))
lemma ac (N s L f j:V) (X:s+1<=N):O (λ b:M (N+L)=>o f (s+1) b=j/\o f (s+1) b<=fh s (co b)+L)<=40/sqrt ((1+s:V):U):=by
 J k:∀ n:M L->V,O (λ b:M (N+L)=>fh s (co b)+n (cS s b)=j)<=20/sqrt ((1+s:V):U):=λ n=>by u[O,cv (g:=hF N L (s+1) (λ r c=>I1(r+n c=j))) (λ b hb=>by Y[hF,cS,<- cX X (a:=co b) λ i=>hb (aT L i)];split_ifs<;>rfl),cY L _ ⟨1,λ _ _=>by d<;>nn⟩ N (s+1)];J h3:∀ r∈range (N+1),O (λ a:M N=>cV (s+1) a=r)*O (λ c=>r+n c=j)<=(20/sqrt ((1+s:V):U))*O (λ c=>r+n c=j):=λ r _=>mR (by u[PC,cv (g:=λ a=>if firstHit s a=r then 1 else 0) (λ a ha=>by u[cX X ha])];I pascal_anticonc N s r X) (cz _);p ((aE h3).trans_eq (mul_sum _ _ _).symm).trans ?_;u[show (∑ r∈range (N+1),O λ c:M L=>r+n c=j)=q L (λ c=>∑ r∈range (N+1),I1(r+n c=j)) from (cy _ _ λ _ _=>iB _).symm];I (mL (by I (a5 (λ _=>sum_nonneg λ _ _=>bi _) (λ c=>by A t:∃ r∈range (N+1),r+n c=j;{ob ⟨r0,h4,h0⟩:=t;u[aQ r0];{w[h0]};{intro r _ hn;w[show r+n c≠j by K]};intro h;I absurd h4 h};pn t;u[sum_eq_zero λ r hr=>by w[t r hr]];nn) ⟨1,λ _=>lr⟩).trans_eq (a7 L 1)) z).trans_eq (mO _)
 J h5:=cA (E:=λ b:M (N+L)=>o f (s+1) b=j/\o f (s+1) b<=fh s (co b)+L) (F:=λ b=>fh s (co b)+(if f=0 then 0 else o (f-1) 0 (cS s b))=j\/fh s (co b)+o f 0 (cS s b)=j) λ b hb ⟨t,hbd⟩=>by
  set r:=fh s (co b) with hr;J h6:=cR s (co b);J H:L+(N-r)=(N+L)-r:=D;let wF:=dr r b∘aa H;J G:co wF=cS s b:=by ext i;rfl
  u[db X f hb] at t hbd;v[r] at hbd ⊢;split_ifs at t hbd
  . left;simp_all
  . left;J m:o (f-1) 0 (dr r b)<=L:=(by v[r];K);J l:=(c8 (f-1) 0 wF).2 (by u[<- c4 H];I m);u[G,<- c4 H] at l;v[r] at l;simp_all
  . right;J m:o f 0 (dr r b)<=L:=(by v[r];K);J l:=(c8 f 0 wF).2 (by u[<- c4 H];I m);u[G,<- c4 H] at l;v[r] at l;simp_all
 J h1:=k λ c=>if f=0 then 0 else o (f-1) 0 c;J h2:=k λ c=>o f 0 c;I ((h5.trans (cB _ _)).trans (add_le_add h1 h2)).trans_eq br
lemma dv {N L r:V} (b:M (N+L)) (c:r<=N):T (dr r b) L=T (λ i:Fin L=>b ⟨r+i.1,D⟩) L:=by J a:L+(N-r)=(N+L)-r:=D;u[<- cG a,<- cH (dr r b∘aa a) lr];rfl
lemma dw (b:N3 X) {j:V} {l:Z} (k:B n X j l) {jr:V} (r:j<=jr) (m:jr<=j+7*ts n X j l/24):
    b9 (cd n X j l).1 (cd n X j l).2 (sz n X j l) jr (cd n X j l).2/\jr+D0<n/2:=by
 ob ⟨h,a⟩:=ce b k;x s:=ts n X j l;J f:7*log 9<=24*log 2:=by u[show (7:U)*log 9=log (9^(7:V)) by u[aV];nn,show (24:U)*log 2=log (2^(24:V)) by u[aV];nn];I aW z S
 J c:b9 (cd n X j l).1 (cd n X j l).2 (sz n X j l) jr (cd n X j l).2:=⟨by J:=a.1;K,lr,by
  Y[sub_self,Int.cast_zero,zero_mul,ai];J:((jr-(cd n X j l).1:V):U)<=((j-(cd n X j l).1:V):U)+((7*s/24:V):U):=by ec (by J:=a.1;K:jr-(cd n X j l).1<=(j-(cd n X j l).1)+7*s/24)
  J:((7*s/24:V):U)*24<=7*(s:U):=be (D:7*s/24*24<=7*s);J g:(((cd n X j l).2-l:Z):U)=s:=by ec (af (by J:=a.2.1;K)).symm
  na[a.2.2,aw (S:u1<=9)]⟩
 I ⟨c,b3 b (cf b h.1 c).1⟩
lemma dx (hX:N3 X) {j:V} {l:Z} (hb:B n X j l):let s:=ts n X j l;let k:=n/2-1-j;(1/2:U)<=O (λ b:M k=>o 0 (s+1) b<=k/\Wp n X j l b (o 0 (s+1) b)):=by
 v;x s:=ts n X j l;x k:=n/2-1-j;ob ⟨he,hd⟩:=ce hX hb;J hc:(s:Z)=(cd n X j l).2-l:=af (by J:=hd.2.1;K);x F:=7*s/24+500;x N:=k+s+F+5;x L:=30;J c:k+((N+L)-k)=N+L:=D;u[<- cD k ((N+L)-k),cE c.symm];let E1:M (N+L)->Prop:=λ b=>T b F<=s;let E2:M (N+L)->Prop:=λ b=>s+20<=T (co b:M N) (fh s (co b));let H:M (N+L)->Prop:=λ b=>fh s (co b:M N)+L<o 0 (s+1) b;let E:M (N+L)->Prop:=λ b=>400<=T (cS s b) L;J k4:O E1<=1/100:=by J:7*(s:U)<=24*((7*s/24:V):U)+23:=be (D:7*s<=24*(7*s/24)+23);J:24*((7*s/24:V):U)<=7*(s:U):=be (D:24*(7*s/24)<=7*s);J:(F:U)=((7*s/24:V):U)+500:=be rfl;J hx:=(cP (m:=F) (N:=N+L) (s:=s) (t:=10) D D y (le_min ((bd (y:u0<F)).mpr bnl) y)).trans_lt (mul_lt_mul_of_pos_left (by su bu 10 S) S);norm_num at hx;ln
 J k3:O E2<=1/100:=by u[show O E2=O (λ a:M N=>s+20<=psum a (firstHit s a)) from cD N L (λ a:M N=>s+20<=psum a (firstHit s a)),PC];I (pascal_overshoot N s 20 D).trans S
 J k2:O H<=1/8:=((du N s L 0 D).trans (eL (by nn[L]:((0:V):U)-((L/8:V):U) <= -((3:V):U)))).trans (by have:=bu 3 S;norm_num at this;ln);J k1:O E<=1/8:=by u[show O E=O (λ vw:M L=>400<=psum vw L) from dt N s L D (λ vw:M L=>400<=psum vw L)];J hx:=(cQ (m:=L) (N:=L) (s:=400) (t:=4) (by nn[L]) lr (by nn[L]) (le_min (by nn[L]) (by nn[L]))).trans_lt (mul_lt_mul_of_pos_left (by su bu 4 S) S);norm_num at hx;ln
 J h8:=cF (B:=λ b=>E1 b\/E2 b\/H b\/E b) (G:=λ b=>let bk:=co (b∘aa c);o 0 (s+1) bk<=k/\Wp n X j l bk (o 0 (s+1) bk)) (λ b _ g=>by
  pn g;ob ⟨h1,h2,h3,h4⟩:=g;v[E1,E2,H,E] at h1 h2 h3 h4;set bN:M N:=co b with hbN;set r:=fh s bN with hr;set f:=o 0 (s+1) b;J h0:=cU (N:=N) (L:=L) (m:=F) D D (Nat.lt_of_not_ge h1);u[<- hbN,<- hr] at h0;ob ⟨h5,ha⟩:=dw hX hb (jr:=min (j+f) (j+7*s/24)) D D;J h7:j+f<n/2:=by uf D0 at ha;K
  J k0:s<T b f:=by J h:=(c9 0 (s+1) b D).1;v[f];K
  J hf:T b f<=s+420:=by
   J h6:r<=N:=cR s bN;J:=cJ b (D:f<=r+L);J:=cI r L b (Nat.le_trans h6 (Nat.le_add_right N L));J k6:T b r=T bN r:=(cH b h6).symm;J k5:T (dr r b) L=T (cS s b) L:=by v[r,bN,cS];I dv b (cR s (co b))
   K
  J hw:=ci hX he h5 (l':=l+(T b f:Z)) h7 (λ h=>by J:=h.2.1;K) (by u[abs_le];uf D0;K) (by u[abs_le];uf D0;K);let bS:=b∘aa c;J h9:o 0 (s+1) (co bS)=f:=by J hp:=(c8 0 (s+1) bS).2 (by u[<- c4 c];K);sa[bS,<- c4 c]=>hp
  v[Wp];u[h9,cH bS D,cG c];I ⟨D,hw⟩)
 C[cB E1 λ b=>E2 b\/H b\/E b,cB E2 λ b=>H b\/E b,cB H E]
def Qm (n:V) (X:Z3 n) (a:U) (m:V):U:=sSup (Set.range λ vp:V×Z=>if n/2-m<=vp.1 then ((max (n/2-vp.1) 1:V):U)^a*Q n X vp.1 vp.2 else 0)
lemma dy (n:V) (X:Z3 n) {a:U} (b:0<a) (m:V):∀ vx∈Set.range λ vp:V×Z=>if n/2-m<=vp.1 then ((max (n/2-vp.1) 1:V):U)^a*Q n X vp.1 vp.2 else 0,vx<=((max m 1:V):U)^a:=by rintro _ ⟨⟨j,l⟩,rfl⟩;v;sI h;{I (ba z (bV n X j l).2).trans (bg z (be (D:max (n/2-j) 1<=max m 1)) (bb b))};po
lemma dz (n:V) (X:Z3 n) {a:U} (b:0<a) (m:V):BddAbove (Set.range λ vp:V×Z=>if n/2-m<=vp.1 then ((max (n/2-vp.1) 1:V):U)^a*Q n X vp.1 vp.2 else 0):=⟨_,dy n X b m⟩
lemma dA (n:V) (X:Z3 n) {a:U} (b:0<a) (m:V):1<=Qm n X a m:=by
 J c:u1=if n/2-m<=n/2 then ((max (n/2-n/2) 1:V):U)^a*Q n X (n/2) 0 else 0:=by w[bW n X lr]
 u[c];I le_csSup (dz n X b m) ⟨(n/2,0),rfl⟩
lemma dB (n:V) (X:Z3 n) {a:U} (b:0<a) (m:V):Qm n X a m<=((max m 1:V):U)^a:=csSup_le (Set.range_nonempty _) (dy n X b m)
lemma dC (n:V) (X:Z3 n) {a:U} (g:0<a) {m j:V} (f:n/2-m<=j) (l:Z):Q n X j l<=((max (n/2-j) 1:V):U)^(-a)*Qm n X a m:=by
 J c:u0<((max (n/2-j) 1:V):U):=be (D:0<max (n/2-j) 1);J b:((max (n/2-j) 1:V):U)^a*Q n X j l<=Qm n X a m:=(by w[f]:((max (n/2-j) 1:V):U)^a*Q n X j l=if n/2-m<=j then ((max (n/2-j) 1:V):U)^a*Q n X j l else 0).trans_le (le_csSup (dz n X g m) ⟨(j,l),rfl⟩)
 calc Q n X j l=((max (n/2-j) 1:V):U)^(-a)*(((max (n/2-j) 1:V):U)^a*Q n X j l):=by u[<- mA,<- rpow_add c,neg_add_cancel,rpow_zero,oM]
  _<=_:=mL b z
lemma dD {b:U} (l:0<b) {m:V} (s:3<=m) (r:V):((max (m-r) 1:V):U)^(-b)<=(m:U)^(-b)*e ((2*b*log m/m)*r):=by
 J a:u0<m:=be (D:0<m);J h:u1<=log m:=((by u[<- log_exp 1];I log_lt_log (ax 1) (by C[aU]):u1<log 3).le).trans (aW S (be s));A j:m<=2*r
 . p (rpow_le_one_of_one_le_of_nonpos (be le_max_right (m-r) 1) y).trans ?_
   u[rpow_def_of_pos a,<- eA];apply aX;J n:(m:U)<=2*r:=be j;J:log m*b<=2*b*log m/m*r:=by u[div_mul_eq_mul_div,bd a];J k:0<=b*log m:=mn (bb l) (y:0<=log m);na[n,k]
   ln
 . pn j;J c:u0<((m-r:V):U):=be (D:0<m-r)
   u[show max (m-r) 1=m-r by K,<- div_le_iff₀' (ad a (-b)),rN (bb c),rN (bb a),inv_div_inv,<- div_rpow (bb a) (bb c)];J f:(m:U)/((m-r:V):U)<=e (2*(r:U)/m):=by
    J t:(m:U)/((m-r:V):U)<=1+2*(r:U)/m:=by
     u[di c,show ((m-r:V):U)=(m:U)-r by u[cast_sub D]];J g:(m:U)<=2*((m:U)-r):=by J n:(2*r:U)<=m:=(be (D:2*r<=m));ln
     J:(r:U)<=2*(r:U)/m*((m:U)-r):=by u[div_mul_eq_mul_div,bd a];I (mL g (cN r)).trans_eq br
     ln
    I t.trans (by C[bm (2*(r:U)/m)])
   I ((bg z f (bb l)).trans_eq (exp_mul _ _).symm).trans (eL (by u[show 2*(r:U)/m*b=(2*b/m)*r by rg,show (2*b*log m/m)*r=((2*b/m)*r)*log m by rg];I bn (mn (aF z (bb a)) (cN r)) h))
lemma dE (n:V) (X:Z3 n) {a:U} (c:0<a) {m m0 j r:V} (g:3<=m) (h:n/2-j=m) (b:n/2-m0<=j+r) (l':Z):Q n X (j+r) l'<=(m:U)^(-a)*Qm n X a m0*e ((2*a*log m/m)*r):=by J f:=dC n X c b l';u[show n/2-(j+r)=m-r by K] at f;I f.trans ((mR (dD c g r) (by C[dA n X c m0])).trans_eq br)
lemma dF {a:U} (G:0<a) {m m0 j j0 k:V} (hm:3<=m) (hj:n/2-j=m) (t:j0+k=n/2) (h0:j<=j0) (N:n/2-m0<=j0) (hc:2*a*log m/m<=1/10) (l:Z):
    R n X k j0 l<=(m:U)^(-a)*Qm n X a m0*e ((2*a*log m/m)*((j0-j:V):U)+20*(2*a*log m/m)):=by
 x c:=2*a*log m/m;x H:=(m:U)^(-a)*Qm n X a m0;x s:=H*e (c*((j0-j:V):U));J E:0<=H:=mn z (by C[dA n X G m0]);J g:0<=c:=aF (mn z (aw (be (D:1<=m)))) z;u[dh n X k j0 l 0 0 t];J h1:q k (λ b=>pp n X j0 l b (o 0 0 b)*Q n X (j0+o 0 0 b-1) (l+(T b (o 0 0 b):Z)))<=s*q k (λ b=>e (c*(o 0 0 b:U))):=by u[<- a6];p a5 (λ _=>mn (df _ _ _ _ _ _).1 (bV _ _ _ _).1) (λ b=>?_) ⟨s*e (c*((k+1:V):U)),λ b=>mL (eL (mL (be (cZ 0 0 b).2) g)) z⟩;set f:=o 0 0 b;J L:=(cZ 0 0 b).1;p (a9 (bV _ _ _ _).1 (df _ _ _ _ _ _).2).trans ?_;J F:=dE n X G hm hj (m0:=m0) (r:=(j0-j)+(f-1)) D (l+(T b f:Z));u[show j+((j0-j)+(f-1))=j0+f-1 by K] at F;I F.trans ((mL (eL (mL (be (D:(j0-j)+(f-1)<=(j0-j)+f):(((j0-j)+(f-1):V):U)<=(((j0-j)+f:V):U)) g)) E).trans_eq (by u[ah,mul_add,eA];dsimp[s];rg))
 J h:=dp g hc k 0;Y[Nat.zero_add,Nat.reduceDiv,aS,aN,exp_zero,oM] at h;I (h1.trans (mL h z)).trans_eq (by dsimp[s];u[eA];rg)
lemma dG {a:U} (h:0<a) {m j r:V} {l:Z} (E:3<=m) (t:m<=n/2) (G:j=n/2-m) (f:W n X (j+r) l) (F:2*a*log m/m<=dl/100):Q n X (j+r) l<=e (-dl/2)*((m:U)^(-a)*Qm n X a (m-1))*e ((2*a*log m/m)*r):=by x c:=2*a*log m/m;x s:=(m:U)^(-a)*Qm n X a (m-1);J b:c<=1/10:=F.trans (by J:=bw;uf dl;na[bp]);u[Q,iP f];J g:=dF (X:=X) h E (D:n/2-j=m) (j0:=j+r+1) (k:=n/2-1-(j+r)) (m0:=m-1) (by J:=f.1;K) D D b l;u[show j+r+1-j=r+1 by K] at g;I (mL g (eP _)).trans ((show e (-dl)*(s*e (c*((r+1:V):U)+20*c))=e (-dl+21*c)*s*e (c*r) by u[ah,cast_one,show c*((r:U)+1)+20*c=21*c+c*r by rg,eA,eA];rg).trans_le (mR (mR (eL (by C[bq])) (mn z (by C[dA n X h (m-1)]))) (eP _)))
lemma dH (hX:N3 X) {f:U} (hA:0<f) {m j:V} {l:Z} (hm:3<=m) (L:m<=n/2) (hj:j=n/2-m) (hb:B n X j l) (hc:2*f*log m/m<=dl/100) (hs:(2*f*log m/m)*((ts n X j l+44:V):U)<=dl/40):Q n X j l<=(m:U)^(-f)*Qm n X f (m-1):=by
 x c:=2*f*log m/m;x s:=ts n X j l;x G:=(m:U)^(-f)*Qm n X f (m-1);J r:0<=G:=mn z (by C[dA n X hA (m-1)]);J a:0<=c:=aF (mn z (aw (be (D:1<=m)))) z;J h2:c<=1/10:=hc.trans (by J:=bw;uf dl;na[bp]);J hQ:Q n X j l=R n X (m-1) (j+1) l:=by w[Q,show ¬W n X j l by intro h;C[h.2,hb.2],show n/2-1-j=m-1 by K]
 set t:M (m-1)->Prop:=λ b=>o 0 (s+1) b<=m-1/\Wp n X j l b (o 0 (s+1) b);J g:dl<1:=by uf dl;na[bw,bp]
 J N:e (-dl/2)<=1-dl/4:=by u[show -dl/2=-(dl/2) by rg,aK];I (inv_anti₀ (by C[bq]) (by C[bm (dl/2)]:1+dl/2<=e (dl/2))).trans ((inv_le_iff_one_le_mul₀ (by C[bq])).mpr (by na[bq,g]))
 u[hQ,dh n X (m-1) (j+1) l 0 (s+1) D];J k:q (m-1) (λ b=>pp n X (j+1) l b (o 0 (s+1) b)*Q n X ((j+1)+o 0 (s+1) b-1) (l+(T b (o 0 (s+1) b):Z)))<=G*q (m-1) (λ b=>e (c*(o 0 (s+1) b:U))-(dl/4)*I1(t b)):=by
  u[<- a6];p a5 (λ _=>mn (df _ _ _ _ _ _).1 (bV _ _ _ _).1) (λ b=>?_) ⟨G*e (c*m),λ b=>mL (by J:=eL (mL (be (by J:=(cZ 0 (s+1) b).2;K:o 0 (s+1) b<=m):((o 0 (s+1) b:V):U)<=m) a);J:0<=(dl/4)*I1(t b):=mn (by C[bq]) (bi _);ln) r⟩;set E:=o 0 (s+1) b;J h3:=(cZ 0 (s+1) b).1;u[show (j+1)+E-1=j+E by K];p (a9 (bV _ _ _ _).1 (df _ _ _ _ _ _).2).trans ?_;A hW:t b
  . u[iP hW,mO];J h1:=dG hA hm L hj hW.2 hc;J:1<=e (c*(E:U)):=aX z
    I (h1.trans_eq (show e (-dl/2)*G*e (c*(E:U))=G*(e (-dl/2)*e (c*(E:U))) by rg)).trans (mL (by na[N,bq]) r)
  . u[iN hW,aN,sub_zero];I dE n X hA hm D D _
 J F:q (m-1) (λ b=>e (c*(o 0 (s+1) b:U))-(dl/4)*I1(t b))<=1:=by
  u[cx ⟨e (c*m),λ b=>by u[bc (ax _)];I eL (mL (be (by J:=(cZ 0 (s+1) b).2;K:o 0 (s+1) b<=m):((o 0 (s+1) b:V):U)<=m) a)⟩ ⟨dl/4,λ b=>by d;{u[mO,bc (by C[bq])]};u[aN,abs_zero];C[bq]⟩,a6];J h4:q (m-1) (λ b=>e (c*(o 0 (s+1) b:U)))<=1+dl/20:=(dp a h2 (m-1) (s+1)).trans (by u[<- eA];J:(((s+1+1)/2:V):U)+20<=((s+44:V):U):=be (D:(s+1+1)/2+20<=s+44);I (eL (by na[hs,a]:c*(((s+1+1)/2:V):U)+20*c<=dl/40)).trans ((bv (by C[bq]) (by C[g])).trans y));J h5:(1/2:U)<=q (m-1) (λ b=>I1(t b)):=by J H:n/2-1-j=m-1:=D;J h0:=dx hX hb;v at h0;u[cE H.symm,O] at h0;p h0.trans_eq ?_;cg;ext b;Y[t,Wp,<- c4 H,cG H,s,H];split_ifs<;>rfl
  na[bq]
 I k.trans (ba r F)
def dI (n:V) (X:Z3 n) (b:∀ {k:V},V->Z->M k->U):∀ {k:V},V->Z->M k->U
 | 0,_,_,_=>0
 | k+1,j,l,a=>
  if B n X j l then
   let r:=o 0 (ts n X j l+1) a;if r<=k+1 then (if Wp n X j l a r then e (-1) else 1)*e (1/8)*b (j+r) (l+(T a r:Z)) (dr r a) else 0
  else
   let r:=o 0 0 a;if _h:r<=k+1 then dI n X b (j+r) (l+(T a r:Z)) (dr r a) else 0
termination_by k _ _ _=>k
decreasing_by J:=(cZ 0 0 a).1;K
def Zp (n:V) (X:Z3 n):V->∀ {k:V},V->Z->M k->U
 | 0,_,_,_,_=>1
 | R+1,_,j,l,b=>dI n X (λ f c a=>Zp n X R f c a) j l b
lemma dJ {R a f h g:V} {c b:Z} {w₁:Fin a->V} {w₂:Fin f->V} (j:a=f) (m:h=g) (l:c=b) (k:∀ i:Fin a,w₁ i=w₂ (aa j i)):Zp n X R h c w₁=Zp n X R g b w₂:=by subst j m l;cg;ext i;I k i
lemma dK (n:V) (X:Z3 n):∀ (R k j:V) (l:Z) (a:M k),0<=Zp n X R j l a/\Zp n X R j l a<=e (1/8)^R
 | 0,_,_,_,_=>⟨by nn[Zp],by nn[Zp]⟩
 | R+1,k,j,l,a=>by
  induction k using Nat.strongRecOn generalizing j l with
  | ind k h=>
   cases k with
   | zero=>I ⟨by w[Zp,dI],by w[Zp,dI];po⟩
   | succ k=>
    u[Zp,dI];A g:B n X j l
    . sR[g];A b:o 0 (ts n X j l+1) a<=k+1
      . u[iP b];J f:=dK n X R (k+1-o 0 (ts n X j l+1) a) (j+o 0 (ts n X j l+1) a) (l+(T a (o 0 (ts n X j l+1) a):Z)) (dr (o 0 (ts n X j l+1) a) a)
        J c:(if Wp n X j l a (o 0 (ts n X j l+1) a) then e (-1) else 1)<=1:=by d;{I e1 S};I lr
        I ⟨mn (mn (by d<;>po) z) f.1,(mM (mR c z) f.2 f.1 z).trans_eq (by u[oM,pow_succ'])⟩
      . u[iN b];I ⟨lr,z⟩
    . sR[g];sI b;{I h _ (by J:=(cZ 0 0 a).1;K) _ _ _};I ⟨lr,z⟩
lemma dL (hX:N3 X):∀ (R k j:V) (l:Z),k=n/2-1-j->q k (Zp n X R j l)<=1
 | 0,k,j,l,_=>by w[Zp,a7]
 | R+1,k,j,l,t=>by
  induction k using Nat.strongRecOn generalizing j l with
  | ind k ih=>
   cases k with
   | zero=>w[Zp,dI,E_pascal]
   | succ k=>
    A hB:B n X j l
    . x s:=ts n X j l;J L:e (-1)<1/2:=by su bu 1 S
      let g:∀ k' r h:V,M k'->U:=λ _ r h F=>(if W n X (j+r) (l+(h:Z)) then e (-1) else 1)*e (1/8)*Zp n X R (j+r) (l+(h:Z)) F;J f:Zp n X (R+1) j l (k:=k+1)=λ b=>if o 0 (s+1) b<=k+1 then g _ (o 0 (s+1) b) (T b (o 0 (s+1) b)) (dr (o 0 (s+1) b) b) else 0:=by ext b;w[Zp,dI,hB,s,g]
      u[f,dn (k+1) (s+1) g];set c:M (k+1)->Prop:=λ b=>o 0 (s+1) b<=k+1/\Wp n X j l b (o 0 (s+1) b);J a:q (k+1) (λ b=>if o 0 (s+1) b<=k+1 then q (k+1-o 0 (s+1) b) (g _ (o 0 (s+1) b) (T b (o 0 (s+1) b))) else 0)<=e (1/8)*q (k+1) (λ b=>1-(1-e (-1))*I1(c b)):=by
       u[<- a6];p a5 (λ b=>by d;{I a4 λ _=>mn (mn (by d<;>po) z) (dK n X R _ _ _ _).1};I lr) (λ b=>?_) ⟨e (1/8),λ b=>ba z (by J:0<=(1-e (-1))*I1(c b):=mn y (bi _);ln)⟩;A m:o 0 (s+1) b<=k+1
       . sR[m,g,a6];J hZ:=dL hX R (k+1-o 0 (s+1) b) (j+o 0 (s+1) b) (l+(T b (o 0 (s+1) b):Z)) D
         A E:Wp n X j l b (o 0 (s+1) b)
         . Y[Wp] at E;sR[E,c,Wp,m,and_self,mO,show 1-(1-e (-1))=e (-1) by rg];I (ba z hZ).trans_eq (ap _ _)
         . Y[Wp] at E;sR[E,c,Wp,m,and_false,aN,sub_zero,oM,mO];I ba z hZ
       . sR[m,c,false_and,aN,sub_zero];po
      u[cx ⟨1,λ _=>S⟩ ⟨1,λ _=>by u[aM,abs_of_nonneg y];I (ba y (by d<;>nn)).trans (by C[ax (-1)])⟩,a7,a6] at a;J G:(1/2:U)<=q (k+1) (λ b=>I1(c b)):=by J N:n/2-1-j=k+1:=t.symm;J h0:=dx hX hB;v at h0;u[cE N.symm,O] at h0;p h0.trans_eq ?_;cg;ext b;Y[c,Wp,<- c4 N,cG N,s,t]
      J H:e (1/8)<=5/4:=(bv S S).trans S;J h1:1-(1-e (-1))*q (k+1) (λ b=>I1(c b))<=3/4:=(by na[L,G]);I a.trans (by na[H,h1,ax (1/8)])
    . J f:Zp n X (R+1) j l (k:=k+1)=λ b=>if o 0 0 b<=k+1 then Zp n X (R+1) (j+o 0 0 b) (l+(T b (o 0 0 b):Z)) (dr (o 0 0 b) b) else 0:=by ext b;w[Zp,dI,hB]
      u[f,dn (k+1) 0 λ k' r h F=>Zp n X (R+1) (j+r) (l+(h:Z)) F,<- a7 (k+1) 1];I a5 (λ b=>by d;{I a4 λ _=>(dK n X (R+1) _ _ _ _).1};I lr) (λ b=>by sI m;{I ih _ (by J:=(cZ 0 0 b).1;K) _ _ D};nn) ⟨1,λ _=>lr⟩
abbrev ip (a:V):U:=((1+a:V):U)
def sp (b:U) (a:V):U:=(256:U)^(b+12)*ip a^4
def dM (b:U) (a:V):V:=a+1+cl (sp b a)
def dN (b:U):V->V->V
 | 0,a=>a
 | t+1,a=>dN b t (dM b a)
lemma dO (a:U):∀ (t q₁ q₂:V),q₁<=q₂->dN a t q₁<=dN a t q₂
 | 0,_,_,h=>h
 | t+1,q₁,q₂,h=>dO a t _ _ (by J b:sp a q₁<=sp a q₂:=mL (pL z (be (D:1+q₁<=1+q₂)) 4) z;J:=Nat.ceil_mono b;uf dM;K)
lemma dQ (b:U):∀ (t a:V),a<=dN b t a
 | 0,_=>lr
 | t+1,a=>(by uf dM;K:a<=dM b a).trans (dQ b t _)
def dS {k:V} (b:M k) (a:V):V:=if a=0 then 0 else o (a-1) 0 b
lemma dT {k:V} (b:M k) (a c:V) (f:dS b a<=k):dS b (a+1+c)=dS b a+o c 0 (dr (dS b a) b):=by
 cases a with | zero=>w[dS,cr] | succ a=>sR[dS,add_eq_zero_iff,one_ne_zero,and_false,ao] at f ⊢;u[show a+1+1+c-1=a+1+c by K];I dd a c b f
lemma dU (hX:N3 X) {vA:U} (hA:1<=vA) {k j0 P0:V} {l0:Z} {vw:M k}
    (hkj:k=n/2-1-j0) (hP:o P0 0 vw<=k) (hsm:∀ L<P0,Bp n X j0 l0 vw (dS vw L)->cL n X j0 l0 vw (dS vw L)<sp vA L):
    ∀ (t R E f:V),R+E<=t->dN vA (R+E) f<=P0->((Icc f P0).filter λ L=>Wp n X j0 l0 vw (dS vw L)).card<=E->
      e ((R:U)/8-(((Icc (f+1) P0).filter λ L=>Wp n X j0 l0 vw (dS vw L)).card:U))<=Zp n X R (j0+dS vw f) (l0+(T vw (dS vw f):Z)) (dr (dS vw f) vw)
 | _,0,_,_,_,_,_=>by Y[Zp,aS,zero_div,zero_sub];I e1 (neg_nonpos.mpr (cN _))
 | 0,_+1,_,_,ht,_,_=>D
 | t+1,R+1,E,f,ht,k5,kd=>by
  x G:=dS vw f;x j:=j0+G;x l:=l0+(T vw G:Z);x m:=dr G vw;set Wf:V->Prop:=λ L=>Wp n X j0 l0 vw (dS vw L);set F:V->V:=λ a=>((Icc a P0).filter Wf).card;J k1:dN vA (R+E) (dM vA f)<=P0:=by sa[show R+1+E=(R+E)+1 by K,dN]=>k5
  J he:dM vA f<=P0:=(dQ vA (R+E) _).trans k1;J N:f<P0:=a2 (by uf dM;K) he;J hb:∀ L,L<=P0->dS vw L<=k:=λ L hq=>by uf dS;d;{I n0 _};I (c6 (L-1) P0 0 vw D).trans hP
  J h0:=hb f (bb N);J h4:k-G=(k-G-1)+1:=by J h1:=dT vw f 0 h0;u[ai] at h1;J h2:=(cZ 0 0 m).1;J h3:=hb (f+1) D;v[m,G] at h1 h2 ⊢;K
  J h7:∀ {a b:V},b<=a->F a<=F b:=λ h=>card_le_card (filter_subset_filter _ (Icc_subset_Icc_left h));J hf:∀ {a b c:V},a<=c->c<b->c<=P0->Wf c->F b+1<=F a:=λ {a b c} h1 h2 h3 hW=>by u[<- card_insert_of_notMem (a:=c) (by simp;K)];I card_le_card λ vx hx=>by Y[mem_insert,aH,mem_Icc] at hx ⊢;rcases hx with rfl|⟨⟨m0,k8⟩,h⟩;{I ⟨⟨h1,h3⟩,hW⟩};I ⟨⟨by K,k8⟩,h⟩
  let H:=m∘aa h4.symm;u[dJ (w₁:=m) (w₂:=H) h4 rfl rfl (λ i=>by w[H]),Zp,dI];A hB:B n X j l
  . sR[hB];x s:=ts n X j l;x r:=o 0 (s+1) m
    J ke:s+1<=3*cl (sp vA f):=by
     J k4:=(ce hX hB).2;J ka:=hsm f N hB;J k2:u1<=sp vA f:=by sa[sp]=>mM (one_le_rpow S y) (one_le_pow₀ (be (D:1<=1+f)) (n:=4)) S z
     J h9:=mn (cN (j-(cd n X j l).1)) (aw (S:u1<=9));J kb:(s:U)=(((cd n X j l).2-l:Z):U):=by ec af (by J:=k4.2.1;K)
     ec (by pc;na[k4.2.2,ka,log_two_gt_d9,lc (sp vA f),k2,h9,kb,cN s]:((s+1:V):U)<=3*(cl (sp vA f):U))
    J h5:r<=k-G:=by J h1:=(c7 (s+1) m).trans (c6 ((s+1)/3) (cl (sp vA f)) 0 m D);J h2:=dT vw f (cl (sp vA f)) h0;J h3:=hb (dM vA f) he;uf dM at h3;v[r,m,G] at h1 h2 ⊢;K
    ob ⟨vd,hd,k9⟩:=dc (s+1) m h5;x g:=f+1+vd;x j1:=j0+dS vw g;x l1:=l0+(T vw (dS vw g):Z);J kc:g<=dM vA f:=by uf dM;K
    J k0:dS vw g=G+r:=by v[g,r];u[k9];I dT vw f vd h0
    u[(c4 h4.symm 0 (s+1) m).symm,iP (D:r<=(k-G-1)+1)];J ha:l+(T H r:Z)=l1:=by v[l,l1,H,m];u[cG h4.symm,k0,cI G _ vw h0];pc;rg
    J h6:Zp n X R (j+r) (l+(T H r:Z)) (dr r H)=Zp n X R j1 l1 (dr (dS vw g) vw):=dJ D D ha λ i=>by w[dr,H,m];cg;ext;dsimp;K
    v[Wp];u[h6];Y[show o 0 (s+1) m=r from rfl,show j+r=j1 by K,ha];v[j1,l1];J hc:=dU hX hA hkj hP hsm t R E g D ((dO vA (R+E) g (dM vA f) kc).trans k1) ((h7 D).trans kd);A h8:Wf g
    . Y[Wf,Wp] at h8;u[iP h8]
      J:(F (g+1):U)+1<=F (f+1):=be hf D D D h8;I ((by u[<- eA,<- eA];I eL (by pc;ln):e (((R+1:V):U)/8-F (f+1))<=e (-1)*e (1/8)*e ((R:U)/8-F (g+1)))).trans (mL hc z)
    . Y[Wf,Wp] at h8;u[iN h8,oM]
      J:(F (g+1):U)<=F (f+1):=be h7 D;I ((by u[<- eA];I eL (by pc;ln):e (((R+1:V):U)/8-F (f+1))<=e (1/8)*e ((R:U)/8-F (g+1)))).trans (mL hc z)
  . sR[hB];x r:=o 0 0 m;x g:=f+1;x j1:=j0+dS vw g;x l1:=l0+(T vw (dS vw g):Z)
    J k7:Wf f:=⟨D,by ct k3;pn k3;I hB ⟨D,k3⟩⟩;J kf:1<=E:=by J h1:=card_pos.mpr ⟨f,mem_filter.mpr ⟨mem_Icc.mpr ⟨lr,bb N⟩,k7⟩⟩;v[Wf] at h1;K
    J k0:dS vw g=G+r:=dT vw f 0 h0;J h5:r<=k-G:=by J:=hb g D;K
    u[(c4 h4.symm 0 0 m).symm,dP (D:r<=(k-G-1)+1)];J ha:l+(T H r:Z)=l1:=by v[l,l1,H,m];u[cG h4.symm,k0,cI G _ vw h0];pc;rg
    J h6:dI n X (λ j' l' w'=>Zp n X R j' l' w') (j+r) (l+(T H r:Z)) (dr r H)=Zp n X (R+1) j1 l1 (dr (dS vw g) vw):=by change Zp n X (R+1) (j+r) (l+(T H r:Z)) (dr r H)=_;I dJ D D ha λ i=>by w[dr,H,m];cg;ext;dsimp;K
    u[h6];J k6:F g<=E-1:=by J h1:=hf lr (D:f<g) (bb N) k7;v[F,Wf] at h1 ⊢;K
    J hc:=dU hX hA hkj hP hsm t (R+1) (E-1) g D ((dO vA (R+1+(E-1)) g (dM vA f) (by uf dM;K)).trans (by sa[show R+1+(E-1)=R+E by K]=>k1)) k6;J:(F (g+1):U)<=F g:=be h7 D;I (eL y).trans hc
def dV (n:V) (X:Z3 n) (g:U) (f h:V) {k:V} (j0:V) (c:Z) (a:M k):Prop:=
 o f 0 a<=k/\(∀ b<f,Bp n X j0 c a (dS a b)->cL n X j0 c a (dS a b)<sp g b)/\((range (f+1)).filter λ b=>Wp n X j0 c a (dS a b)).card<=h
lemma dW (s:N3 X) {f:U} (E:1<=f) (R b k j0:V) (c:Z) (j:k=n/2-1-j0):
    O (dV n X f (dN f (R+b) 0) b j0 c (k:=k))<=e ((b:U)-(R:U)/8):=by
 x l:=dN f (R+b) 0;J m:Icc 0 l=range (l+1):=by ext r;simp
 let t:M k->Prop:=λ a=>e ((R:U)/8-b)<=Zp n X R j0 c a;J G:O (dV n X f l b j0 c (k:=k))<=O t:=cA λ a _ ⟨hP,hsm,hWm⟩=>by u[<- m] at hWm;J g:=dU s E j hP hsm (R+b) R b 0 lr lr hWm;J:(((Icc 1 l).filter λ r=>Wp n X j0 c a (dS a r)).card:U)<=b:=be (card_le_card (filter_subset_filter _ (Icc_subset_Icc_left (n0 1)))).trans hWm;J H:Zp n X R (j0+dS a 0) (c+(T a (dS a 0):Z)) (dr (dS a 0) a)=Zp n X R j0 c a:=dJ (by w[dS]) (by w[dS]) (by w[dS,bX]) (λ _=>by w[dS,dr];rfl);u[H] at g;I (eL y).trans g
 J F:O t<=q k (Zp n X R j0 c)/e ((R:U)/8-b):=by u[O,bd (ax _),ap,<- a6];I a5 (λ _=>by d<;>po) (λ a=>by sI h;{su h};su (dK n X R k j0 c a).1) ⟨_,λ a=>(dK n X R k j0 c a).2⟩
 p (G.trans F).trans ?_;u[bl,<- aK,show -((R:U)/8-b)=(b:U)-(R:U)/8 by rg];I a9 (eP _) (dL s R k j0 c j)
lemma dX {a c:U} (g:0<=a) (f:5*a<=c):e (-c)<=u4^(-a):=by
 J b:u4<=e 5:=by have:=bt 5 S;norm_num at this;ln
 p (eL (y:-c <= -(5*a))).trans ?_;u[show -(5*a)=5*(-a) by rg,exp_mul,rN (eP 5),rN S];I inv_anti₀ z (bg S b g)
lemma dY {b c:U} (j:1<=b) (a:V) (h:5*(b+5)+2*ip a<=c):e (-c)<=u4^(-(b+5))/ip a^2:=by
 J g:e (-c)<=e (-(5*(b+5)))*e (-(2*ip a)):=by u[<- eA];I eL y
 J f:e (-(2*ip a))<=(ip a^2)⁻¹:=by u[aK,show 2*ip a=ip a+ip a by rg,eA,<- sq];I inv_anti₀ z (pL z (by C[bm (ip a)]) 2)
 I g.trans ((mM (dX y lr) f z z).trans_eq (bl _ _).symm)
lemma dZ (a:V):∑ vp∈range a,(ip vp^2)⁻¹<=2:=by
 J h:∀ N:V,∑ vp∈range (N+1),(ip vp^2)⁻¹<=2-((N+1:V):U)⁻¹:=λ N=>by
  induction N with | zero=>nn | succ N ih=>
   u[sum_range_succ];J c:u0<(N+1:V):=z;J b:u0<(N+2:V):=z;J f:(ip (N+1)^2)⁻¹<=((N+1:V):U)⁻¹-((N+2:V):U)⁻¹:=by u[show ip (N+1)=((N+2:V):U) by dsimp[ip];cg;K,inv_sub_inv c.ne' b.ne',bl,show ((N+2:V):U)-((N+1:V):U)=1 by pc;rg,oM];I inv_anti₀ z (by u[sq];pc;nl)
   ln
 cases a with | zero=>nn | succ a=>I (h a).trans (by J:u0<=((a+1:V):U)⁻¹:=z;ln)
lemma d1 {a:U} (b:0<a):log a<=2*sqrt a:=by J h:=log_le_sub_one_of_pos (sqrt_pos.mpr b);u[log_sqrt (bb b)] at h;ln
lemma d2 (b:V) {a:U} (c:0<a):a^b*e (-a)<=((b+1:V):U)^(b+1)/a:=by
 J f:(a/((b+1:V):U))^(b+1)<=e a:=(pL z (by C[bm (a/((b+1:V):U))]:a/((b+1:V):U)<=e (a/((b+1:V):U))) (b+1)).trans_eq (by u[<- ag];cg;field_simp [(z:u0<((b+1:V):U)).ne']);u[div_pow,di z] at f;u[aK,<- bl,bf (ax a) c]
 calc a^b*a=a^(b+1):=(aB a b).symm
  _<=_:=y
lemma d3:log 9<10/3*log 2/\log 9<3:=by
 J b:3*log 9<10*log 2:=by u[show (3:U)*log 9=log (9^(3:V)) by u[aV];nn,show (10:U)*log 2=log (2^(10:V)) by u[aV];nn];I log_lt_log z S
 J a:u9<e 3:=by u[show e 3=e 1^3 by u[<- ag];nn];I (S:u9<(2.7:U)^3).trans (pow_lt_pow_left₀ (by C[exp_one_gt_d9]) S S)
 I ⟨y,by u[<- log_exp 3];I log_lt_log S a⟩
def d4 (n:V) (X:Z3 n) (H:V) (a:Z) (j:V) (l:Z):Prop:=
 sz n X j l<(((cd n X j l).2-a:Z):U)*log 2/\(((cd n X j l).2-(a+(H:Z)):Z):U)*log 2<=sz n X j l
lemma d5 (hX:N3 X) {j f W0 H:V} {l g:Z} (hb:B n X j l) (F:B n X f g) (hd:(cd n X j l).2<g) (hc:g<=(cd n X j l).2+(H:Z)) (k0:j+ts n X j l/4<=f+W0) (hf:f<=j+ts n X j l/4+W0) (ha:30*(W0+H)+30<=ts n X j l):
    d4 n X H (cd n X j l).2 f g/\(cd n X f g).1<=f/\f<=(cd n X f g).1+H:=by
 x c:=cd n X j l;x ss:=sz n X j l;x s:=ts n X j l;x a:=cd n X f g;x G:=sz n X f g;J h:=(ce hX hb).2;J b:=(ce hX F).2;change b9 c.1 c.2 ss j l at h;change b9 a.1 a.2 G f g at b;J h4:c≠a:=λ he=>by have:=b.2.1;u[<- he] at this;K
 J E:G<((a.2-c.2:Z):U)*log 2:=by
  ct r;pn r;x k:=(g-c.2).toNat;x m:=max a.1 (f-k);J N:b9 a.1 a.2 G m c.2:=⟨le_max_left _ _,by J:=b.2.1;K,by
   A h5:a.1<=f-k
   . J h7:((m-a.1:V):U)=((f-a.1:V):U)-k:=by v[m];u[max_eq_right h5,show f-k-a.1=(f-a.1)-k by K,cast_sub D]
     J h6:((a.2-c.2:Z):U)=((a.2-g:Z):U)+k:=be (D:a.2-c.2=(a.2-g)+(k:Z));u[h7,h6];na[b.2.2,aW (S:u0<2) (S:u3<=9),cN k]
   . v[m];u[max_eq_left (D:f-k<=a.1),Nat.sub_self,aS,zero_mul,aL];I r⟩
  J h0:b9 c.1 c.2 ss m c.2:=⟨by J:=h.1;K,lr,by
   Y[sub_self,Int.cast_zero,zero_mul,ai];J h1:((m-c.1:V):U)<=((j-c.1:V):U)+((s/4:V):U)+W0:=by ec (by J:=h.1;J:=b.1;K:m-c.1<=(j-c.1)+s/4+W0)
   J h2:((s/4:V):U)*4<=s:=be (D:s/4*4<=s);J h3:((c.2-l:Z):U)=s:=by ec (af (by J:=h.2.1;K)).symm
   J h9:30*(W0:U)<=s:=be (D:30*W0<=s);J h8:((m-c.1:V):U)*log 9<=((j-c.1:V):U)*log 9+(17/60:U)*s*log 9:=by na[h1,h2,h9,log_pos (S:u1<9)]
   na[h8,h.2.2,h3,d3.1,cN s,aw (S:u1<=9)]⟩
  I cj hX hb F h4 h0 N
 J L:((a.2-(c.2+(H:Z)):Z):U)*log 2<=G:=by J:((a.2-(c.2+(H:Z)):Z):U)<=((a.2-g:Z):U):=be (D:a.2-(c.2+(H:Z))<=a.2-g);na[b.2.2,mn (cN (f-a.1)) (aw (S:u1<=9)),aw (S:u1<=2)]
 J t:f<=a.1+H:=by J:((a.2-c.2:Z):U)=((a.2-g:Z):U)+((g-c.2:Z):U):=be (br:a.2-c.2=(a.2-g)+(g-c.2));J h2:((g-c.2:Z):U)<=H:=be (D:g-c.2<=(H:Z));J:f-a.1<H:=be (by na[b.2.2,E,aW (S:u0<2) (S:u3<=9),log_pos (S:u1<2),log_pos (S:u1<9),cN H]:((f-a.1:V):U)<H);K
 I ⟨⟨E,L⟩,b.1,t⟩
lemma d6 (hX:N3 X) {g j2 H:V} {f l2 b:Z} {a:U} (hc:B n X g f) (hb:B n X j2 l2) (h6:cd n X g f≠cd n X j2 l2) (h5:100<=a) (hH:8*(H:U)<=a) (h4:a<=sz n X g f) (h3:a<=sz n X j2 l2) (h8:d4 n X H b g f) (h7:d4 n X H b j2 l2) (t:(cd n X g f).1<=(cd n X j2 l2).1):Nat.floor (a/10)<=(cd n X j2 l2).1-(cd n X g f).1:=by
 ob ⟨ha,h0⟩:=h8;ob ⟨h9,N⟩:=h7;ct E;pn E;x r:=cd n X g f;x j:=cd n X j2 l2;x m:=Nat.floor (a/2);set s:Z:=b+(m:Z);J G:(m:U)<=a/2:=Nat.floor_le y;J hd:a/2-1<m:=by C[Nat.lt_floor_add_one (a/2)]
 J k:0<log 2:=log_pos S;J l:log 2<1:=by C[log_two_lt_d9]
 J F:∀ {c:Z},a<((c-b:Z):U)*log 2->s<=c:=λ {c} h=>by J:(m:Z)<c-b:=be (by push_cast at h ⊢;na[G,k,l,h5,h]:((m:Z):U)<((c-b:Z):U));K
 J L:∀ c:Z,((c-s:Z):U)=((c-(b+(H:Z)):Z):U)+((H:U)-m):=λ c=>be (D:c-s=(c-(b+(H:Z)))+((H:Z)-(m:Z)));J h1:b9 j.1 j.2 (sz n X j2 l2) j.1 s:=⟨lr,F (h3.trans_lt h9),by Y[Nat.sub_self,aS,zero_mul,aL];J:=L j.2;na[N]⟩;J h2:b9 r.1 r.2 (sz n X g f) j.1 s:=⟨t,F (h4.trans_lt ha),by
  J he:((j.1-r.1:V):U)<a/10:=((by ec E:((j.1-r.1:V):U)<(Nat.floor (a/10):U))).trans_le (Nat.floor_le y);J:=L r.2;na[h0,d3.1,cN (j.1-r.1)]⟩
 I cj hX hc hb h6 h2 h1
set_option maxHeartbeats 800000 in
lemma d7 {vA:U} (hA:1<=vA) (G:V):
    ∃ S0:U,0<S0/\∀ {n:V} {X:Z3 n},N3 X->∀ {j k:V} {l:Z},B n X j l->S0<=ts n X j l->
      let s:=ts n X j l;O (λ b:M k=>o G (s+1) b<=k/\Bp n X j l b (o G (s+1) b)/\sp vA G<=cL n X j l b (o G (s+1) b))<=u4^(-(vA+4))/ip G^2:=by
 x s':=sp vA G;x F:=5*(vA+5)+2*ip G;x B0:=u4^(-(vA+5))/ip G^2;x hc:=u4^(vA+5)*ip G^2;x K6:=(6000000:U)*F^2;J x2:0<vA:=y;J s8:u1<=ip G:=be (D:1<=1+G);J s9:0 < ip G:=y;J uc:(G:U)<=ip G:=be (D:G<=1+G);J u7:u1<=u4^(vA+5):=one_le_rpow S y;J k6:0<=hc:=z;J E:(32:U)<=F:=y;J h9:0<F:=y;J t4:F<=6*(vA+5)*ip G:=bnl;x qL:=cl (2*F)+1;x L:=8*qL;x qY:=cl F+10;x vY:=4*qY;x H5:=8*L+cl (64*F)+2;x H:=vY+H5;J x1:16*F<=L:=by J:=lc (2*F);pC[L,qL];ln
 J ka:u0<L:=y;J r5:(L:U)<=16*F+16:=by J:=ay (y:0<=2*F);pC[L,qL];ln
 J kb:(H:U)<=205*F:=by J:=ay (y:0<=F);J:=ay (y:0<=64*F);pC[H,vY,qY,H5];ln
 J rc:216000000*(vA+5)^2*u4^(vA+5)<=(256:U)^(vA+12):=by
  J se:e 2<=256/20:=by u[show e 2=e 1^2 by u[<- ag];nn];na[aU,ax 1]
  J h2:(vA+5)^2<=(256/20:U)^(vA+5):=((pL y (by C[bm (vA+5)]:vA+5<=e (vA+5)) 2).trans_eq (by u[sq (e (vA+5)),<- eA,show (vA+5)+(vA+5)=2*(vA+5) by rg,exp_mul])).trans (bg z se y);I (by J:=mM (S:(216000000:U)<=256^(7:V)) h2 z z;na[ad (S:u0<20) (vA+5)]:216000000*(vA+5)^2*u4^(vA+5)<=256^(7:V)*((256/20:U)^(vA+5)*u4^(vA+5))).trans_eq (by u[<- mul_rpow S S,div_mul_cancel₀ _ S,<- rpow_natCast,<- rpow_add S];cg;pc;rg)
 J kd:K6*hc<=s':=by J t5:F^2<=36*(vA+5)^2*ip G^2:=(pL y t4 2).trans_eq br;I ((mR (mL t5 (S:u0<=6000000)) k6).trans_eq (by dsimp[K6,hc];rg)).trans (mR rc z)
 J k7:u1<=hc:=(oM 1).symm.trans_le (mM u7 (one_le_pow₀ s8 (n:=2)) S z);J h0:K6<=s':=(bn z k7).trans kd;J k2:0<s':=by v[K6] at h0;no[h0,E]
 J h8:100<=s':=by v[K6] at h0;no[h0,E]
 J r9:8*(H:U)<=s':=by v[K6] at h0;no[h0,E,kb]
 set S0:U:=(K6*hc)^2;p ⟨S0,z,λ {n X} hX {j k l} hb hs=>?_⟩;v;x c0:=cd n X j l;x s:=ts n X j l;J me:K6*hc<=sqrt s:=le_sqrt_of_sq_le hs;J h6:K6<=sqrt s:=(bn z k7).trans me;J kc:=mul_self_sqrt (cN s);J k0:36000000*F^2<=s:=by J tf:6000*F<=sqrt s:=(by v[K6] at h6;no[h6,E]);no[tf,kc,bh s,h9]
 J n2:u0<s:=by no[k0,E]
 x Qs:=sqrt (s*F);x W1:=cl (16*Qs)+2;x W0:=W1+L;J h7:0<=Qs:=sqrt_nonneg _;J m3:16*Qs+2<=W1:=by have:=lc (16*Qs);pC[W1];lo[this]
 J m0:(W1:U)<=16*Qs+3:=by have:=ay (mn S h7:0<=16*Qs);pC[W1];lo[this]
 J r4:sqrt F<=F:=sqrt_le_iff.mpr ⟨bb h9,by no[E]⟩;J n4:Qs<=s/(6000000*F):=by
  v[Qs];u[sqrt_mul (cN s),bd (by lo[h9])];J h1:6000000*F*sqrt F<=sqrt s:=by v[K6] at h6;no[r4,h6,E,bh F]
  I (show sqrt s*sqrt F*(6000000*F)=sqrt s*(6000000*F*sqrt F) by rg).trans_le ((mL h1 (bh s)).trans_eq kc)
 J m4:1000*F<=Qs:=by
  v[Qs];u[sqrt_mul (cN s)];J h1:u1<=sqrt F:=one_le_sqrt.mpr (by lo[E]);J h2:1000*F<=sqrt s:=by v[K6] at h6;no[h6,E]
  I (show 1000*F=1000*F*1 by rg).trans_le (mM h2 h1 S (bh s))
 J k4:(W1:U)<=s/1000:=by
  J h1:16*(s/(6000000*F))<=s/10000:=by u[aR,bf (by lo[h9]) S];no[n2,E]
  J h2:(3:U)<=s/2000:=by no[k0,E]
  lo[m0,n4,h1,h2]
 J t2:(W0:U)+H<=s/100:=by pC[W0];no[k4,r5,kb,k0,E]
 x m1:=s/4+W1;x m2:=s/4-W1;J k1:4*((s/4:V):U)<=s:=be (D:4*(s/4)<=s);J ke:(s:U)<=4*((s/4:V):U)+3:=be (D:s<=4*(s/4)+3);J n6:1<=m2:=by J:W1+2<=s/4:=be (by no[k4,ke,k0,E]:(W1:U)+2<=((s/4:V):U));K
 J nb:u0<m1:=be (D:0<m1);J n8:u0<m2:=be (D:0<m2);x N:=k+s+m1+5;J k3:k+((N+L)-k)=N+L:=D;u[<- cD k ((N+L)-k) (λ b:M k=>o G (s+1) b<=k/\Bp n X j l b (o G (s+1) b)/\s'<=cL n X j l b (o G (s+1) b)),cE k3.symm];let Et:M (N+L)->Prop:=λ b=>let bk:=co (b∘aa k3);o G (s+1) bk<=k/\Bp n X j l bk (o G (s+1) bk)/\s'<=cL n X j l bk (o G (s+1) bk);let E1:M (N+L)->Prop:=λ b=>T b m1<=s;let E2:M (N+L)->Prop:=λ b=>s+1<=T b m2;let E3:M (N+L)->Prop:=λ b=>fh s (co b:M N)+L<o G (s+1) b;let E4:M (N+L)->Prop:=λ b=>s+vY<=T (co b:M N) (fh s (co b));let E5:M (N+L)->Prop:=λ b=>H5<=T (cS s b) L;J k5:=mL (dY hA G lr) (S:u0<=2);J kf:Qs^2=s*F:=sq_sqrt (mn (cN s) (bb h9));J td:O E1<=2*B0:=by
  J n9:(m1:U)<=s:=by pC[m1];lo[k1,k4]
  J he:64*Qs<=4*(m1:U)-s:=by pC[m1];lo[ke,m3]
  I (cP (m:=m1) (N:=N+L) (s:=s) (t:=F) D D (by lo[he,h7]) (le_min ((bd nb).mpr (by no[he,kf,n9,h9,h7])) (by lo[he,m4,E]))).trans k5
 J tb:O E2<=2*B0:=by
  J n7:(m2:U)<=s:=by have:(m2:U)<=((s/4:V):U):=(be Nat.sub_le (s/4) W1);lo[this,k1]
  J he:64*Qs<=((s+1:V):U)-4*m2:=by have:(m2:U)=((s/4:V):U)-W1:=(be (cast_sub (D:W1<=s/4)));pc;lo[this,k1,m3]
  I (cQ (m:=m2) (N:=N+L) (s:=s+1) (t:=F) n6 D (by lo[he,h7]) (le_min ((bd n8).mpr (by no[he,kf,n7,h9,h7])) (by lo[he,m4,E]))).trans k5
 J ta:O E3<=B0:=(du N s L G D).trans (by u[show (G:U)-((L/8:V):U)=-(((L/8:V):U)-G) by rg];I dY hA G (by have:L/8=qL:=D;u[this];have:=lc (2*F);pC[qL];ln));J t9:O E4<=B0:=by
  u[show O E4=O (λ a:M N=>s+vY<=psum a (firstHit s a)) from cD N L (λ a:M N=>s+vY<=psum a (firstHit s a)),PC];p (pascal_overshoot N s vY D).trans ?_;J u5:∀ t:V,16*((4*(t+10):U)+2)<=4^(t+10):=λ t=>by induction t with | zero=>nn | succ t ih=>u[show t+1+10=(t+10)+1 by K,aB];pc;ln
  J sd:e F<=4^qY:=(eL (by J:=lc F;pC[qY];ln:F<=qY)).trans (by u[show e (qY:U)=e 1^qY by u[<- ag,mO]];I pL (eP 1) (by C[aU]) qY);J u6:16*((vY:U)+2)*e F<=2^vY:=(mM (by J:=u5 (cl F);pC[vY,qY];ln) sd z z).trans_eq (by u[<- pow_add,show (4:U)=2^2 by nn,<- pow_mul];cg;K);J hY:16*((vY:U)+2)*(u3^vY)⁻¹<=e (-F):=by
   u[aK,<- bl,di z]
   calc 16*((vY:U)+2)=16*((vY:U)+2)*e F*(e F)⁻¹:=by field_simp [(ax F).ne']
    _<=2^vY*(e F)⁻¹:=mR u6 z
    _=_:=ap _ _
  I hY.trans (dY hA G lr)
 J t8:O E5<=2*B0:=by
  u[show O E5=O (λ vw:M L=>H5<=psum vw L) from dt N s L D (λ vw:M L=>H5<=psum vw L)];J ma:4*(L:U)+64*F<=(H5:U)-4*L:=by have:=lc (64*F);pC[H5];lo[this]
  I (cQ (m:=L) (N:=L) (s:=H5) (t:=F) D lr (by lo[ma,ka,h9]) (le_min ((bd ka).mpr (by no[ma,ka,h9])) (by lo[ma,ka]))).trans k5
 x Ds:=Nat.floor (s'/10);J r8:s'/20<=Ds:=by lo[h8,Nat.lt_floor_add_one (s'/10)]
 J r7:1<=Ds:=be (by lo[r8,h8]:u1<=Ds);set Cs:Finset V:=(Icc (j+s/4-W0-H) (j+s/4+W0)).filter λ jc=>∃ j1 l1,B n X j1 l1/\(cd n X j1 l1).1=jc/\s'<=sz n X j1 l1/\d4 n X H c0.2 j1 l1;J te:Cs.card<=(2*W0+H)/Ds+1:=by
  let f:V->V:=λ jc=>(jc-(j+s/4-W0-H))/Ds;J hi:Set.InjOn f (Cs:Set V):=λ a ha b hb r0=>by
   ct m9;Y[mem_coe,Cs,aH,mem_Icc] at ha hb;ob ⟨j1,l1,r3,k9,n1,nf⟩:=ha.2;ob ⟨j2,l2,r2,k8,mf,nd⟩:=hb.2;J u8:Ds<=max a b-min a b:=by
    rcases lt_or_gt_of_ne m9 with h|h
    . u[max_eq_right (bb h),min_eq_left (bb h),<- k9,<- k8];I d6 hX r3 r2 (λ h=>m9 (by u[<- k9,<- k8,h])) h8 r9 n1 mf nf nd D
    . u[max_eq_left (bb h),min_eq_right (bb h),<- k9,<- k8];I d6 hX r2 r3 (λ h=>m9 (by u[<- k9,<- k8,h])) h8 r9 mf n1 nd nf D
   J ub:=ha.1.1;J ua:=hb.1.1;dsimp[f] at r0;J hx:=Nat.div_add_mod (a-(j+s/4-W0-H)) Ds;J hy:=Nat.div_add_mod (b-(j+s/4-W0-H)) Ds;J ue:=Nat.mod_lt (a-(j+s/4-W0-H)) r7;J ud:=Nat.mod_lt (b-(j+s/4-W0-H)) r7;u[r0] at hx;K
  J hm:Set.MapsTo f (Cs:Set V) (range ((2*W0+H)/Ds+1):Set V):=λ jc h=>by Y[mem_coe,Cs,aH,mem_Icc,mem_range] at h ⊢;J:=Nat.div_le_div_right (c:=Ds) (D:jc-(j+s/4-W0-H)<=2*W0+H);dsimp[f];K
  sa[card_range]=>card_le_card_of_injOn f hm hi
 set Sx:Finset V:=Cs.biUnion λ jc=>(Icc jc (jc+H)).image (·-j);J t6:Sx.card<=Cs.card*(H+1):=(card_biUnion_le).trans ((sum_le_sum (g:=λ _=>H+1) λ _ _=>card_image_le.trans (by u[Nat.card_Icc];K)).trans_eq (by simp));let EG:M (N+L)->Prop:=λ b=>∃ vx∈Sx,o G (s+1) b=vx/\o G (s+1) b<=fh s (co b:M N)+L;J s3:O Et<=O (λ b=>E1 b\/E2 b\/E3 b\/E4 b\/E5 b)+O EG:=(cA λ b rb hd=>by
  A hB:E1 b\/E2 b\/E3 b\/E4 b\/E5 b;{I Or.inl hB};right;pn hB;ob ⟨h1,h2,h3,h4,h5⟩:=hB;let bS:=b∘aa k3;J mc:o G (s+1) b=o G (s+1) (co bS):=by J hp:=(c8 G (s+1) bS).1 hd.1;sa[bS,<- c4 k3]=>hp
  J s7:T b (o G (s+1) b)=T (co bS) (o G (s+1) (co bS)):=by u[mc,cH bS hd.1,cG k3]
  v[Et,Bp,cL] at hd;u[<- s7,<- mc] at hd;v[E1,E2,E3,E4,E5] at h1 h2 h3 h4 h5;set bN:M N:=co b with hbN;set r:=fh s bN with hr;set τ:=o G (s+1) b;x j1:=j+τ;x l1:=l+(T b τ:Z);J s6:m2<r:=by ct x0;J sb:=(cT (b:=bN) (D:s+1<=N) (λ i=>rb (aT L i))).2.2.1;have:=cJ bN (D:r<=m2);u[cH b (D:m2<=N)] at this;u[<- hr] at sb;K
  J s5:r<=m1:=by have:=cU (N:=N) (L:=L) (m:=m1) D D (Nat.lt_of_not_ge h1);rwa[<- hbN,<- hr] at this
  J mb:r<=τ:=by v[τ,r,bN];u[db (D:s+1<=N) G rb];d<;>K
  J s0:s<T b τ:=by J h:=(c9 G (s+1) b D).1;v[τ];K
  J rf:T b τ<=s+H:=by
   J n3:r<=N:=cR s bN;J:=cJ b (D:τ<=r+L);J:=cI r L b (Nat.le_trans n3 (Nat.le_add_right N L));J k7:T b r=T bN r:=(cH b n3).symm;J x3:T (dr r b) L=T (cS s b) L:=by v[r,bN,cS];I dv b (cR s (co b))
   K
  J s4:(s:Z)=(cd n X j l).2-l:=af (by J:=(ce hX hb).2.2.1;K);J m7:=d5 hX hb hd.2.1 (W0:=W0) (H:=H) D D (by v[s,j1,W0,m2] at s6 mb ⊢;K) (by v[s,j1,W0,m1] at s5 h3 ⊢;K) (be (by pc;no[t2,k0,E]:((30*(W0+H)+30:V):U)<=s));I ⟨τ,mem_biUnion.mpr ⟨(cd n X j1 l1).1,mem_filter.mpr ⟨mem_Icc.mpr ⟨D,D⟩,⟨j1,l1,hd.2.1,rfl,hd.2.2,m7.1⟩⟩,mem_image.mpr ⟨j1,mem_Icc.mpr ⟨m7.2.1,m7.2.2⟩,D⟩⟩,rfl,Nat.le_of_not_lt h3⟩).trans (cB _ _)
 J t7:O EG<=2*B0:=by
  J hf:0<s'/20:=by lo[k2]
  x vD:=(2*(W0:U)+H)/(s'/20);J h1:O EG<=(Sx.card:U)*(40/sqrt ((1+s:V):U)):=(cC Sx _).trans ((aE λ vx _=>ac N s L G vx D).trans_eq (by u[sum_const,nsmul_eq_mul]));J t0:(((2*W0+H)/Ds:V):U)<=vD:=by u[bd hf];I (mL r8 (cN _)).trans (be Nat.div_mul_le_self (2*W0+H) Ds)
  J hC:(Cs.card:U)<=vD+1:=by have:(Cs.card:U)<=(((2*W0+H)/Ds:V):U)+1:=(be te);lo[this,t0]
  J t1:(Sx.card:U)<=(vD+1)*((H:U)+1):=((by ec t6:(Sx.card:U)<=Cs.card*((H:U)+1))).trans (mR hC z);J m8:0<sqrt s:=sqrt_pos.mpr n2;J nc:=div_le_div_of_nonneg_left (S:u0<=40) m8 (sqrt_le_sqrt (Nat.cast_le.mpr (D:s<=1+s)));J t3:2*(W0:U)+H<=32*Qs+400*F:=by pC[W0];lo[m0,r5,kb,E]
  J ra:400*F/(s'/20)<=1:=by u[div_le_one hf];v[K6] at h0;no[h0,E]
  J n5:vD+1<=32*Qs/(s'/20)+2:=by have:vD<=32*Qs/(s'/20)+400*F/(s'/20):=(by u[<- add_div];I dR t3 (bb hf));lo[this,ra]
  J m6:B0=hc⁻¹:=by v[B0,hc];u[rN S,bl,mul_inv]
  J s2:(32*Qs)/(s'/20)*(206*F)*(40/sqrt s)<=B0:=by v[Qs];u[m6,<- one_div,sqrt_mul (cN s),show (32*(sqrt s*sqrt F))/(s'/20)*(206*F)*(40/sqrt s)=5273600*(F*sqrt F)/s' by field_simp [m8.ne',k2.ne'];rg,bf k2 (by lo[k7]),oM];I (mR (by v[K6];no[r4,E,bh F]:5273600*(F*sqrt F)<=K6) k6).trans kd
  J s1:2*(206*F)*(40/sqrt s)<=B0:=by u[m6,<- one_div,aR,bf m8 (by lo[k7]),oM];I (mR (by v[K6];no[E]:2*(206*F)*40<=K6) k6).trans me
  J m5:0<=32*Qs/(s'/20)+2:=by have:=aF (mn (S:u0<=32) h7) (bb hf);lo[this]
  J r6:0<=(H:U)+1:=z;J r1:(Sx.card:U)<=(32*Qs/(s'/20)+2)*(206*F):=t1.trans (mM n5 (by lo[kb,E]) r6 m5);I h1.trans ((mM r1 nc (aF S (sqrt_nonneg _)) (mn m5 (by lo[E]))).trans (by u[add_mul,add_mul];lo[s2,s1]))
 J md:O Et<=10*B0:=by lo[s3,td,tb,ta,t9,t8,t7,cB E1 λ b=>E2 b\/E3 b\/E4 b\/E5 b,cB E2 λ b=>E3 b\/E4 b\/E5 b,cB E3 λ b=>E4 b\/E5 b,cB E4 E5]
 J rd:10*u4^(-(vA+5))<=u4^(-(vA+4)):=by u[show -(vA+4)=-(vA+5)+1 by rg,rpow_add S,rpow_one];lo[ad (S:u0<20) (-(vA+5))]
 I md.trans ((aR _ _ _).trans_le (dR rd (pow_nonneg (bb s9) 2)))
lemma d8 {k:V} (h g c:U) (j f a:M k->Prop):
    q k (λ b=>h*I1(j b)+g*(I1(f b)+I1(a b)+c))=h*O j+g*(O f+O a+c):=by
 J n:∃ B,∀ b,|h*I1(j b)|<=B:=⟨|h|,λ _=>by u[aM];d<;>simp⟩;J m:∀ b,|(I1(f b)+I1(a b))+c|<=2+|c|:=λ b=>(abs_add_le _ _).trans (by d<;>norm_num);J l:∃ B,∀ b,|g*(I1(f b)+I1(a b)+c)|<=B:=⟨|g| * (2+|c|),λ b=>by u[aM];I mL (m b) (abs_nonneg _)⟩;u[a8 n l,a6,a6,a8 ⟨2,λ _=>by d<;>nn⟩ ⟨|c|,λ _=>lr⟩,a8 (iB f) (iB a),a7];rfl
lemma d9 {a:U} (hA:1<=a):∃ M3:V,100<=M3/\∀ {n:V} {X:Z3 n},N3 X->∀ {m j:V} {l:Z},M3<=m->m<=n/2->j=n/2-m->B n X j l->dl/40<(2*a*log m/m)*((ts n X j l+44:V):U)->Q n X j l<=(m:U)^(-a)*Qm n X a (m-1):=by
 x Wm:=cl (5*(a+5)/dl);x R0:=8*Wm+40*cl (a+5);x g:=dN a (R0+Wm) 0;choose S0 hS0 hl7 using λ vp:V=>d7 hA vp;set Sm:U:=∑ vp∈range g,S0 vp;x vK:=cl a;set cM:U:=1/40000;x K1:=((vK+1:V):U)^(vK+1);x Ck:=cM^(vK+1);J m3:0<a:=y;J h3:0<cM:=by uf cM;nn
 x Ma:=cl (((1000*a*(Sm+100)/dl)^2)+1000);x Mb:=cl (K1*16/Ck+(g+1:U)*1000+2000);p ⟨max Ma (max Mb 1000),D,λ {n X} hX {m j l} hmM hmn hj hb hbig=>?_⟩;x s:=ts n X j l;x k:=m-1;x c:=u4^(-(a+5));x QM:=(m:U)^(-a)*Qm n X a k;J hd:0<c:=z;J r:u0<m:=be (D:0<m);J m8:(1000:U)<=m:=be (D:1000<=m);J hQ:Q n X j l=R n X k (j+1) l:=by w[Q,show ¬W n X j l by intro h;C[h.2,hb.2],show n/2-1-j=k by K]
 J nf:0<=Sm:=sum_nonneg λ vp _=>bb (hS0 vp);J mc:Sm<=s:=by
  J r4:u1<=m:=be (D:1<=m);J ma:1000*a*(Sm+100)/dl<=sqrt m:=le_sqrt_of_sq_le (by J:=(lc _).trans (by ec (D:Ma<=m):((Ma:V):U)<=m);ln);J k3:=mul_self_sqrt (cN m);J h1:1000*a*(Sm+100)*sqrt m<=dl*m:=(mR ((di bq).mp ma) (bh m)).trans_eq (by u[mul_right_comm,k3,ap]);J nc:(Sm+100)*(2*a*log m/m)<=dl/40:=by u[aR,di r];J h2:=mL (d1 r) (mn (y:0<=Sm+100) (y:0<=2*a));na[h1,h2,bq,r]
  J n4:0<2*a*log m/m:=div_pos (mul_pos z (log_pos (be (D:1<m)))) r;J ka:Sm+100<((s+44:V):U):=(mul_lt_mul_iff_right₀ n4).mp y;push_cast at ka;ln
 J md:7*s<=24*m:=by have:=(dw hX hb D lr).2;uf D0 at this;K
 J hW:e (-(dl*Wm))<=c:=dX y (by J:=(di bq).mp (lc (5*(a+5)/dl));ln);J hR:e ((Wm:U)-(R0:U)/8)<=c:=by u[show (Wm:U)-(R0:U)/8=-((R0:U)/8-Wm) by rg];I dX y (by J:=lc (a+5);pC[R0];ln)
 let E1:M k->Prop:=λ b=>19*m/20<=o (g+1) (s+1) b;let E2:M k->Prop:=λ b=>∃ H∈range g,o H (s+1) b<=k/\Bp n X j l b (o H (s+1) b)/\sp a H<=cL n X j l b (o H (s+1) b);let E3:M k->Prop:=λ b=>o 0 (s+1) b<=k/\dV n X a g Wm (j+o 0 (s+1) b) (l+(T b (o 0 (s+1) b):Z)) (dr (o 0 (s+1) b) b);J n6:O E1<=(1/4:U)*(m:U)^(-a):=by
  x m1:=18*m/20;x L1:=m/20-1;x N1:=k+s+m1+5;J hc:k+((N1+L1)-k)=N1+L1:=D;u[<- cD k ((N1+L1)-k) E1,cE hc.symm];J n2:=cA (E:=λ b:M (N1+L1)=>E1 (co (b∘aa hc))) (F:=λ b=>T b m1<=s\/fh s (co b:M N1)+L1<o (g+1) (s+1) b) λ b hb n8=>by ct he;pn he;J:=cU (N:=N1) D D he.1;let bS:=b∘aa hc;J k2:=(c8 (g+1) (s+1) bS).2 (by u[<- c4 hc];K);u[<- c4 hc] at k2;v[E1,bS] at n8 k2;K
  J m2:0<=K1:=pow_nonneg (cN _) _;J h6:0<Ck:=aC h3 _;J k8:=(lc (K1*16/Ck+(g+1:U)*1000+2000)).trans (Nat.cast_le.mpr (D:Mb<=m));J nb:((g+1:V):U)*1000+2000<=m:=by push_cast;C[k8,aF (mn m2 (S:u0<=16)) (bb h6)]
  J k7:K1*16/Ck<=m:=by C[k8,cN g]
  J nd:e (-(cM*m))<=(1/16:U)*(m:U)^(-a):=by
   u[rN (bb r),<- bl,bd (ad r a),ap];J n3:(m:U)^a<=(m:U)^vK:=(rpow_le_rpow_of_exponent_le (be (D:1<=m)) (lc a)).trans_eq (rpow_natCast _ _);J k6:=d2 vK (mul_pos h3 r);u[mul_pow] at k6;J h1:(m:U)^vK*e (-(cM*m))<=K1/(Ck*m):=by u[bd (mul_pos h6 r)];I (show (m:U)^vK*e (-(cM*m))*(Ck*m)=(cM^vK*(m:U)^vK*e (-(cM*m)))*(cM*m) by v[Ck];u[aB];rg).trans_le ((mR k6 (bb (mul_pos h3 r))).trans_eq (div_mul_cancel₀ _ (mul_pos h3 r).ne'))
   J h2:K1/(Ck*m)<=1/16:=by u[bf (mul_pos h6 r) S];C[(di h6).mp k7]
   I (mR n3 (eP _)).trans (h1.trans h2)
  J r6:O (λ b:M (N1+L1)=>T b m1<=s)<=2*e (-(cM*m)):=by
   J k9:u0<m1:=be (D:0<m1);J:(m:U)*(89/100)<=m1:=by J:18*(m:U)<=20*(m1:U)+19:=be (D:18*m<=20*m1+19);ln
   J:(m1:U)<=m:=be (D:m1<=m);J:(s:U)<=(24/7:U)*m:=by J:7*(s:U)<=24*(m:U):=be md;ln
   I cP (m:=m1) (N:=N1+L1) (s:=s) (t:=cM*m) D D y (le_min ((bd k9).mpr (by uf cM;nl)) (by uf cM;ln))
  J r5:=(du N1 s L1 (g+1) D).trans (eL (by J:(m:U)<=20*(L1:U)+39:=be (D:m<=20*L1+39);J:(L1:U)<=8*((L1/8:V):U)+7:=be (D:L1<=8*(L1/8)+7);uf cM;ln:((g+1:V):U)-((L1/8:V):U)<= -(cM*m)));I (n2.trans (cB _ _)).trans (by C[aJ (bb r) (-a)])
 J r8:O E2<=2*u4^(-(a+4)):=by p (cC (range g) _).trans ((aE λ H hq=>hl7 H hX hb ((single_le_sum (λ vp _=>bb (hS0 vp)) hq).trans mc)).trans ?_);sr[bl,<- mul_sum];I (mL (dZ g) z).trans_eq (ap _ _)
 J r7:O E3<=c:=by u[O];set G:∀ k' r0 sm:V,M k'->U:=λ _ r0 sm vw=>I1(dV n X a g Wm (j+r0) (l+(sm:Z)) vw);u[show (λ b:M k=>I1(E3 b))=λ b=>if o 0 (s+1) b<=k then G (k-o 0 (s+1) b) (o 0 (s+1) b) (psum b (o 0 (s+1) b)) (dr (o 0 (s+1) b) b) else 0 by ext b;A h:o 0 (s+1) b<=k<;>w[E3,G,h],dn k (s+1) G,<- a7 k c];I a5 (λ b=>by d;{I a4 λ _=>bi _};I lr) (λ b=>by sI ht;{I (dW hX hA R0 Wm (k-o 0 (s+1) b) (j+o 0 (s+1) b) (l+(T b (o 0 (s+1) b):Z)) D).trans hR};I bb hd) ⟨_,λ _=>lr⟩
 u[hQ,dh n X k (j+1) l (g+1) (s+1) D];J r1:=dA n X m3 k;J k0:0<=QM:=mn z y;x C1:=Qm n X a k;x C2:=u4^a*QM;J h7:0<=C2:=mn z k0;let f:M k->U:=λ b=>pp n X (j+1) l b (o (g+1) (s+1) b)*Q n X ((j+1)+o (g+1) (s+1) b-1) (l+(T b (o (g+1) (s+1) b):Z));J m6:∀ b:M k,o (g+1) (s+1) b<19*m/20->Q n X ((j+1)+o (g+1) (s+1) b-1) (l+(T b (o (g+1) (s+1) b):Z))<=C2:=λ b ka=>by
  set τ:=o (g+1) (s+1) b;x h8:=max (n/2-((j+1)+τ-1)) 1;J m9:=(cZ (g+1) (s+1) b).1;J kd:u0<h8:=be (D:0<h8);J hq:=dC n X m3 (m:=k) (j:=(j+1)+τ-1) D (l+(T b τ:Z));J n1:(m:U)/20<=h8:=by J:(m:U)<=20*(h8:U):=(be (D:m<=20*h8));ln
  J k5:(h8:U)^(-a)<=u4^a*(m:U)^(-a):=by u[rN (bb kd),rN (bb r),<- bl,<- one_div,bf (ad kd a) (ad r a),oM];I (show (m:U)^a=u4^a*((m:U)/20)^a by u[<- mul_rpow S (aF (bb r) S),mul_div_cancel₀ _ S]).trans_le (mL (bg (aF (bb r) S) n1 y) z)
  I hq.trans ((mR k5 y).trans_eq (by dsimp[C2,QM];rg))
 J me:∀ b:M k,f b<=C1*I1(E1 b)+C2*(I1(E2 b)+I1(E3 b)+c):=λ b=>by
  set τ:=o (g+1) (s+1) b;x j1:=(j+1)+τ-1;x l1:=l+(T b τ:Z);J h1:=df n X (j+1) l b τ;J h2:=bV n X j1 l1;v[f];A h0:E1 b
  . sR[h0,mO];J r3:0<=C2*(I1(E2 b)+I1(E3 b)+c):=mn h7 (by J:=bi (E2 b);J:=bi (E3 b);C[hd])
    J:pp n X (j+1) l b τ*Q n X j1 l1<=1:=(a9 h2.1 h1.2).trans h2.2;ln
  . sR[h0,aN,aL];J m0:=m6 b (by uf E1 at h0;K)
    A k1:E2 b\/E3 b
    . I (a9 h2.1 h1.2).trans (m0.trans (bn h7 (by rcases k1 with h|h<;>d<;>C[hd])))
    . pn k1;ob ⟨m5,m4⟩:=k1;sR[m5,m4,aL]
      J L:o 0 (s+1) b<=k:=(c6 0 (g+1) (s+1) b (n0 _)).trans (by uf E1 at h0;K);J n5:=de (s+1) g b L;x r0:=o 0 (s+1) b;x vw:=dr r0 b;x j2:=j+r0;x l2:=l+(T b r0:Z);J ha:∀ H,H<=g->r0+dS vw H=o H (s+1) b:=λ H _=>by cases H with | zero=>w[dS,r0] | succ H=>sR[dS,add_eq_zero_iff,one_ne_zero,and_false,ao];I (de (s+1) H b L).symm
      J mb:∀ H<g,Bp n X j2 l2 vw (dS vw H)->cL n X j2 l2 vw (dS vw H)<sp a H:=λ H hq n9=>by
       ct kc;pn kc;apply m5;p ⟨H,mem_range.mpr hq,(c6 H (g+1) (s+1) b D).trans (by uf E1 at h0;K),?_,?_⟩
       . v[Bp] at n9 ⊢;rwa[<- ha H (bb hq),<- aq,cI r0 _ b L,ah,<- aq]
       . v[cL] at kc ⊢;rwa[<- ha H (bb hq),<- aq,cI r0 _ b L,ah,<- aq]
      x cw:=((range (g+1)).filter λ H=>Wp n X j2 l2 vw (dS vw H)).card;J kf:Wm<cw:=by ct kb;pn kb;I m4 ⟨L,by v[r0,vw] at n5 ⊢;uf E1 at h0;K,mb,kb⟩
      J ke:((range (g+1)).filter λ H=>Wp n X j l b (o H (s+1) b)).card=cw:=
       a3 Finset.card (Finset.ext λ H=>by Y[Wp,aH,mem_range];p and_congr_right λ hq=>by u[<- ha H D,<- aq,cI r0 _ b L,ah,<- aq])
      J k4:e (-dl)^((range (g+1)).filter λ H=>Wp n X j l b (o H (s+1) b)).card<=e (-(dl*Wm)):=by u[ke,<- ag];I eL (by J:(Wm:U)<=cw:=be (bb kf);na[bq])
      J mf:pp n X (j+1) l b τ<=c:=(dg j l b g (s+1) (by uf E1 at h0;K)).trans (k4.trans hW);I (mM mf m0 h2.1 (bb hd)).trans_eq (ap _ _)
 J n7:q k f<=C1*O E1+C2*(O E2+O E3+c):=by u[<- d8 C1 C2 c E1 E2 E3];I a5 (λ _=>mn (df _ _ _ _ _ _).1 (bV _ _ _ _).1) me ⟨C1+C2*(2+c),λ b=>by J:=ba (y:0<=C1) (bj (E1 b));J:=mL (by J:=bj (E2 b);J:=bj (E3 b);ln:I1(E2 b)+I1(E3 b)+c<=2+c) h7;ln⟩
 x h9:=2*u4^(-(a+4))+c+c;J m7:u4^a*h9<=1/2:=by
  J hf:∀ t:V,u4^a*u4^(-(a+(t:U)))=(u4^t)⁻¹:=λ t=>by u[<- rpow_add S,show a+ -(a+(t:U))=-(t:U) by rg,rN S,rpow_natCast]
  J h4:=hf 4;J h5:=hf 5;push_cast at h4 h5;J:2*(u4^(4:V))⁻¹+2*(u4^(5:V))⁻¹<=1/2:=S;C[show u4^a*h9=2*(u4^a*u4^(-(a+4)))+2*(u4^a*c) by dsimp[h9];rg]
 J m9:C1*O E1<=(1/4:U)*QM:=(mL n6 y).trans_eq (by dsimp[C1,QM];rg);J r2:C2*(O E2+O E3+c)<=(1/2:U)*QM:=(mL (by dsimp[h9];ln) h7).trans ((show C2*h9=(u4^a*h9)*QM by dsimp[C2];rg).trans_le (mR m7 k0));I n7.trans y
lemma ea {a:U} (hA:1<=a):∃ c:V,100<=c/\(∀ m:V,c<=m->2*a*log m/m<=dl/100)/\∀ {n:V} {X:Z3 n},N3 X->∀ m:V,m<=n/2->Qm n X a m<=(c:U)^a:=by
 ob ⟨M3,h5,h2⟩:=d9 hA;x M1:=cl ((800*a/dl)^2+100);x c:=max M3 (max M1 100);J f:∀ m:V,c<=m->2*a*log m/m<=dl/100:=λ m hm=>by J k:u0<m:=be (D:0<m);J L:800*a/dl<=sqrt m:=le_sqrt_of_sq_le (by J:=(lc _).trans (by ec (D:M1<=m):((M1:V):U)<=m);ln);J s:=mul_self_sqrt (cN m);u[di k];J H:800*a*sqrt m<=dl*m:=(mR ((di bq).mp L) (bh m)).trans_eq (by u[mul_right_comm,s,ap]);na[d1 k,bh m,hA,H,bq,k]
 p ⟨c,D,f,λ {n X} hX m=>?_⟩;induction m with
 | zero=>intro _;I (dB n X y 0).trans (bg (cN _) (be (D:max 0 1<=c)) y)
 | succ m ih=>
  intro h;A E:m+1<=c
  . I (dB n X y (m+1)).trans (bg (cN _) (be (D:max (m+1) 1<=c)) y)
  . pn E;J h4:=dA n X (y:0<a) m;J h3:0<=Qm n X a m:=y
    J g:Qm n X a (m+1)<=Qm n X a m:=csSup_le (Set.range_nonempty _) (by
     rintro _ ⟨⟨j,l⟩,rfl⟩;v;sI hj
     . A h0:n/2-m<=j
       . I (by w[h0]:((max (n/2-j) 1:V):U)^a*Q n X j l=if n/2-m<=j then ((max (n/2-j) 1:V):U)^a*Q n X j l else 0).trans_le (le_csSup (dz n X (y:0<a) m) ⟨(j,l),rfl⟩)
       . J b:j=n/2-(m+1):=D;u[show max (n/2-j) 1=m+1 by K];J t:=f (m+1) D
         J G:Q n X j l<=((m+1:V):U)^(-a)*Qm n X a m:=by
          A hW:W n X j l
          . J H:=dG y D h b (r:=0) (by su hW) t;Y[ai,aS,aN,exp_zero,mO,ao] at H
            I H.trans (a9 (mn (aJ (cN _) _) h3) (e1 (by C[bq])))
          . J hB:B n X j l:=⟨D,by ct F;pn F;I hW ⟨D,F⟩⟩
            A N:(2*a*log ((m+1:V):U)/((m+1:V):U))*((ts n X j l+44:V):U)<=dl/40
            . su dH hX y D h b hB t N
            . pn N;su h2 hX (by v[c] at E;K) h b hB N
         I (mL G z).trans_eq (by u[<- mA,<- rpow_add (be (D:0<m+1):u0<((m+1:V):U)),add_neg_cancel,rpow_zero,oM])
     . ln)
    I g.trans (ih D)
lemma eb (l:U) (_hA:0<l):∃ vC:U,0<vC/\∀ n:V,1<=n->∀ X:ZMod (3^n),N3 X->‖syracChar n X‖<=vC*(n:U)^(-l):=by
 x b:=max l 1;J N:1<=b:=le_max_right l 1;J c:0<b:=y;J h0:l<=b:=le_max_left l 1;ob ⟨g,h3,r,L⟩:=ea N;J E:u0<g:=be (D:0<g);p ⟨(3*(g:U))^b*e 1,z,λ n hn X hX=>?_⟩;J a:u0<n:=be (D:0<n);suffices h:‖syracChar n X‖<=(3*(g:U))^b*e 1*(n:U)^(-b) from h.trans (mL (rpow_le_rpow_of_exponent_le (be hn) y) (mn (aJ (y:0<=3*(g:U)) _) (eP 1)));A G:n<2*g
 . J:‖syracChar n X‖<=1:=(b2 n X).trans (bU n X (n/2) 0 0).2
   J:u1<=(3*(g:U))^b*(n:U)^(-b):=by u[rN (bb a),<- bl,one_le_div (ad a _)];I bg (bb a) (be (D:n<=3*g)) (bb c)
   na[aX (S:u0<=1)]
 . pn G;x m:=n/2;J f:u0<m:=be (D:0<m);J s:=r m D;J h2:=dA n X c m;J t:0<=Qm n X b m:=y
   J F:20*(2*b*log m/m)<=1:=by J:=bw;uf dl at s;na[bp]
   J hR:R n X m 0 0<=(m:U)^(-b)*Qm n X b m*e 1:=by J h1:=dF (n:=n) (X:=X) c (m:=m) (m0:=m) (j:=0) (j0:=0) (k:=m) D D D lr D (s.trans (by J:=bw;uf dl;na[bp])) 0;Y[Nat.sub_self,aS,aN,aL] at h1;I h1.trans (mL (eL F) (mn (aJ (bb f) _) t))
   J H:(m:U)^(-b)<=3^b*(n:U)^(-b):=by u[rN (bb f),rN (bb a),<- bl,<- one_div,bf (ad f _) (ad a _),oM];I (bg (bb a) (be (D:n<=3*m)) (bb c)).trans_eq (mul_rpow S (bb f))
   I ((b2 n X).trans hR).trans ((mR (mM H (L hX m lr) t (mn (aJ S _) (aJ (bb a) _))) (eP 1)).trans_eq (by u[mul_rpow S (bb E)];rg))
end T4
theorem prop_1_17 (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ ξ : ZMod (3 ^ n), ¬ (3 ∣ ξ.val) →
      ‖syracChar n ξ‖ ≤ C * (n : ℝ) ^ (-A) :=
  T4.eb A hA
end
end Collatz.P.S0019Aux
namespace Collatz.P.S0019Aux
noncomputable section
open Finset Real Fin
open scoped ZMod

private abbrev t3_Z (k:ℕ):=ZMod (3^k)
private abbrev t3_p {m n:ℕ} (h:m≤n):t3_Z n →+* t3_Z m:=ZMod.castHom (pow_dvd_pow 3 h) (t3_Z m)
private abbrev t3_F {m n:ℕ} (h:m≤n) (Z:t3_Z m):Finset (t3_Z n):=univ.filter fun Y=>t3_p h Y=Z
private abbrev t3_P {n:ℕ} (Q:(Fin n->ℕ)->Prop) [DecidablePred Q]:ℝ:=E_geom2 n fun a=>if Q a then 1 else 0
private abbrev t3_o:=offsetRevZMod
private abbrev t3_M {s n:ℕ} (Q:(Fin s->ℕ)->Prop) [DecidablePred Q] (Y:t3_Z n):ℝ:=t3_P fun u=>t3_o s n u=Y∧Q u
private abbrev t3_e {N:ℕ} [NeZero N]:AddChar (ZMod N) ℂ:=ZMod.stdAddChar
private def t3_O (m n:ℕ) (h:m≤n) (g:t3_Z n->ℝ):ℝ:=∑ Y, |g Y-((3:ℝ)^(n-m))⁻¹*∑ W∈t3_F h (t3_p h Y), g W|
private def t3_N (s:ℕ) (u:Fin s->ℕ):ℕ:=∑ r:Fin s, 3^r.1*2^(psum u s-psum u (r.1+1))
private def t3_G (C:ℝ) (n s:ℕ) (u:Fin s->ℕ):Prop:=(∀ r, 1≤r->r≤s->|(psum u r:ℝ)-2*r|≤C*(√((r:ℝ)*log n)+log n))∧(∀ i:Fin s, (u i:ℝ)≤2+C*log n)
private lemma t3_l {a b c:ℝ} (h:b≤c) (ha:0≤a):a*b≤a*c:=mul_le_mul_of_nonneg_left h ha
private lemma t3_r {a b c:ℝ} (h:b≤c) (ha:0≤a):b*a≤c*a:=mul_le_mul_of_nonneg_right h ha
private lemma t3_2:0<log 2:=lt_trans (by norm_num) log_two_gt_d9
private lemma t3_3:log 3/log 2<16/10:=(div_lt_iff₀ t3_2).mpr (by nlinarith [log_three_lt_d9,log_two_gt_d9])
private lemma t3_1 {n:ℕ} (hn:3≤n):1≤log n:=((lt_log_iff_exp_lt (by positivity)).mpr (exp_one_lt_three.trans_le (by exact_mod_cast hn))).le
private lemma t3_x {x:ℝ} (hx:0<x) (k:ℕ):x^k=exp ((k:ℝ)*log x):=by rw [← rpow_natCast,rpow_def_of_pos hx,mul_comm]
private lemma t3_i (p:Prop) [Decidable p]:0 ≤ if p then (1:ℝ) else 0:=by split_ifs <;> norm_num
private lemma t3_b {a:Type*} (P:a->Prop) [DecidablePred P]:∃ B, ∀ x, |if P x then (1:ℝ) else 0|≤B:=⟨1,fun _=>by split_ifs <;> norm_num⟩
private lemma t3_m {n} {P Q:(Fin n->ℕ)->Prop} [DecidablePred P] [DecidablePred Q] (h:∀ a, P a->Q a):t3_P P≤t3_P Q:=E_geom2_mono (fun _=>t3_i _) (fun a=>by by_cases hp:P a <;> [simp [hp,h a hp];simp [hp,t3_i]]) ⟨1,fun _=>by split_ifs <;> norm_num⟩
private lemma t3_n {s n} (Q:(Fin s->ℕ)->Prop) [DecidablePred Q] (Y:t3_Z n):0≤t3_M Q Y:=E_geom2_nonneg fun _=>t3_i _
private lemma t3_v (k:ℕ):(2:t3_Z k)*(2:t3_Z k)⁻¹=1:=by simpa using ZMod.coe_mul_inv_eq_one 2 ((by decide : Nat.Coprime 2 3).pow_right k)
private lemma t3_c {m n:ℕ} (h:m≤n):t3_p h ((2:t3_Z n)⁻¹)=(2:t3_Z m)⁻¹:=by have h1:=congr_arg (t3_p h) (t3_v n);rw [map_mul,map_one,map_ofNat (t3_p h) 2] at h1;exact (ZMod.inv_eq_of_mul_eq_one (3^m) 2 _ h1).symm
private lemma t3_k {n} (a:Fin n->ℕ) {j k:ℕ} (h:j≤k):psum a j≤psum a k:=sum_le_sum fun _ _=>by split_ifs <;> omega
private lemma t3_s {n} (a:Fin n->ℕ) {k:ℕ} (hk:k<n):psum a (k+1)=psum a k+a ⟨k,hk⟩:=by rw [show a ⟨k,hk⟩=∑ i, if i=⟨k,hk⟩ then a i else 0 by simp,psum,psum,← sum_add_distrib];exact sum_congr rfl fun _ _=>by simp only [Fin.ext_iff];split_ifs <;> omega
private lemma t3_j {m n:ℕ} (h:m≤n) (a:Fin n->ℕ) {k:ℕ} (hk:k≤m):psum (fun i=>a (castLE h i)) k=psum a k:=Fintype.sum_of_injective (castLE h) (castLE_injective h) _ _ (fun j hj=>by split_ifs with hjk <;> [exact (hj ⟨⟨j.1,lt_of_lt_of_le hjk hk⟩,Fin.ext rfl⟩).elim;rfl]) fun _=>rfl
private lemma t3_q {m:ℕ} (w:Fin (m+1)->ℕ) {r:ℕ} (hr:r≤m):psum (w ∘ castSucc) r=psum w r:=t3_j (Nat.le_succ m) w hr
private lemma t3_a {s t} (u:Fin s->ℕ) (v:Fin t->ℕ) {k:ℕ} (hk:k≤s):psum (append u v) k=psum u k:=by simp [psum,sum_univ_add,show ∀ j:Fin t, ¬(s+j.1<k) from fun _=>by omega]
private lemma t3_g {t d n:ℕ} (h:d≤n) (v:Fin t->ℕ):t3_p h (t3_o t n v)=t3_o t d v:=by simp only [t3_o,offsetRevZMod,map_sum,map_mul,map_pow,t3_c h,map_ofNat (t3_p h) 3]
private lemma t3_t {d t:ℕ} (h:d≤t) (v:Fin t->ℕ):t3_o t d v=t3_o d d (fun i=>v (castLE h i)):=by
 symm;refine Fintype.sum_of_injective (castLE h) (castLE_injective h) _ _ (fun r hr=>?_) (fun r=>by simp [t3_j h v (show r.1+1≤d by omega)])
 have hd:d≤r.1:=(by by_contra hlt;exact hr ⟨⟨r.1,by omega⟩,Fin.ext rfl⟩);simp [show (3:t3_Z d)^r.1=0 by simpa using ZMod.natCast_pow_eq_zero_of_le 3 hd]
private lemma t3_w (a:ℕ):0≤wG2 a:=by unfold wG2;split_ifs <;> positivity
private lemma t3_W:Summable wG2:=Summable.of_nonneg_of_le t3_w (fun a=>by unfold wG2;split_ifs with h <;> [simp [h];exact le_rfl]) (summable_geometric_of_lt_one (by norm_num) (by norm_num))
private lemma t3_0:∑' a, wG2 a=1:=by simpa [E_geom2] using E_geom2_const (0+1) 1
private lemma t3_C (n:ℕ) (c:ℂ):E_geom2C n (fun _=>c)=c:=by induction n with | zero=>rfl | succ n ih=>simp only [E_geom2C,ih,tsum_mul_right,← Complex.ofReal_tsum,t3_0,Complex.ofReal_one,one_mul]
private lemma t3_R (n:ℕ) (f:(Fin n->ℕ)->ℝ):E_geom2C n (fun a=>(f a:ℂ))=(E_geom2 n f:ℂ):=by induction n with | zero=>rfl | succ n ih=>simp only [E_geom2C,E_geom2,ih,← Complex.ofReal_mul,← Complex.ofReal_tsum]
private lemma t3_S (n:ℕ) (c:ℂ) (f:(Fin n->ℕ)->ℂ):E_geom2C n (fun a=>c*f a)=c*E_geom2C n f:=by induction n with | zero=>rfl | succ n ih=>simp only [E_geom2C,ih];rw [← tsum_mul_left];congr 1;funext a;ring
private lemma t3_B {n} {f:(Fin n->ℕ)->ℂ} {B:ℝ} (hf:∀ a, ‖f a‖≤B):‖E_geom2C n f‖≤B:=by
 induction n with | zero=>exact hf elim0 | succ n ih=>refine tsum_of_norm_bounded (one_mul B ▸ (t3_0 ▸ t3_W.hasSum).mul_right B) fun a=>?_;rw [norm_mul,Complex.norm_real,norm_of_nonneg (t3_w a)];exact t3_l (ih fun _=>hf _) (t3_w a)
private lemma t3_U {n} {i:Type*} (s:Finset i) (f:i->(Fin n->ℕ)->ℂ) (hf:∀ x∈s, ∃ B, ∀ a, ‖f x a‖≤B):E_geom2C n (fun a=>∑ x∈s, f x a)=∑ x∈s, E_geom2C n (f x):=by
 induction n with | zero=>rfl | succ n ih=>simp only [E_geom2C];have h1 (a):=ih (fun x v=>f x (cons a v)) fun x hx=>(hf x hx).imp fun _ h _=>h _;simp_rw [h1,mul_sum];exact Summable.tsum_finsetSum fun x hx=>by rcases hf x hx with ⟨B,hB⟩;exact Summable.of_norm_bounded (t3_W.mul_right B) fun a=>by rw [norm_mul,Complex.norm_real,norm_of_nonneg (t3_w a)];exact t3_l (t3_B fun _=>hB _) (t3_w a)
private lemma t3_E {n} {i:Type*} (s:Finset i) (f:i->(Fin n->ℕ)->ℝ) (hf:∀ x∈s, ∃ B, ∀ a, |f x a|≤B):E_geom2 n (fun a=>∑ x∈s, f x a)=∑ x∈s, E_geom2 n (f x):=
 Complex.ofReal_injective (by simp only [Complex.ofReal_sum,← t3_R];exact t3_U s (fun x a=>(f x a:ℂ)) fun x hx=>(hf x hx).imp fun _ h a=>by rw [Complex.norm_real,norm_eq_abs];exact h a)
private lemma t3_K {s n} (Q:(Fin s->ℕ)->Prop) [DecidablePred Q]:∑ Y:t3_Z n, t3_M Q Y=t3_P Q:=by simp only [t3_M,t3_P];rw [← t3_E univ _ fun _ _=>t3_b _];congr 1;funext u;by_cases hQ:Q u <;> simp [hQ]
private lemma t3_d {m n:ℕ} (h:m=n) (F:(Fin n->ℕ)->ℂ):E_geom2C m (fun a=>F (a ∘ Fin.cast h.symm))=E_geom2C n F:=by subst h;rfl
private lemma t3_A (s t:ℕ) (F:(Fin (s+t)->ℕ)->ℂ):E_geom2C (s+t) F=E_geom2C s (fun u=>E_geom2C t (fun v=>F (append u v))):=by
 induction s with
 | zero=>simpa only [E_geom2C,elim0_append] using (t3_d (Nat.zero_add t).symm F).symm
 | succ s ih=>rw [← t3_d (Nat.add_right_comm s 1 t).symm F];simp only [E_geom2C];congr 1;funext a;congr 1;rw [ih];simp only [append_cons]
private lemma t3_I {n} (i:Fin n) (f:ℕ->ℝ):E_geom2 n (fun a=>f (a i))=E_geom2 1 (fun b=>f (b 0)):=by
 induction n with | zero=>exact i.elim0 | succ n ih=>
  refine cases ?_ (fun j=>?_) i
  · change E_geom2 (n+1) (fun a=>f (a 0))=E_geom2 (0+1) (fun b=>f (b 0));simp only [E_geom2,cons_zero,E_geom2_const]
  · conv_lhs => simp only [E_geom2,cons_succ]
    simp_rw [ih j];rw [tsum_mul_right,t3_0,one_mul]
private lemma t3_y {n} {f g:(Fin n->ℕ)->ℝ} (h:∀ a, (∀ i, 1≤a i)->f a=g a):E_geom2 n f=E_geom2 n g:=by
 induction n with | zero=>exact h elim0 fun i=>i.elim0 | succ n ih=>simp only [E_geom2];congr 1;funext a;by_cases ha:a=0 <;> [simp [wG2,ha];exact congrArg _ (ih fun v hv=>h (cons a v) (cases (by simp;omega) hv))]
private lemma t3_u {n l:ℕ} {P:(Fin n->ℕ)->Prop} [DecidablePred P] (hu:∀ a b, (∀ i, 1≤a i)->(∀ i, 1≤b i)->P a->P b->a=b) (hs:∀ a, (∀ i, 1≤a i)->P a->psum a n=l):t3_P P≤((2:ℝ)⁻¹)^l:=by
 classical
 have hg:∀ {m:ℕ} (b:Fin m->ℕ), (∀ i, 1≤b i)->E_geom2 m (fun a=>if a=b then 1 else 0)=((2:ℝ)⁻¹)^psum b m:=by
  intro m;induction m with | zero=>intro b _;simp [E_geom2,psum,Subsingleton.elim elim0 b] | succ m ih=>
   intro b hp;conv_lhs => rw [← cons_self_tail b]
   simp only [E_geom2,cons_inj];rw [tsum_eq_single (b 0) fun x hx=>by simp [hx,E_geom2_const]];simp only [true_and]
   rw [ih (tail b) fun i=>hp i.succ];unfold wG2;rw [ite_eq_right (by have:=hp 0;omega),← pow_add];congr 1
   conv_rhs => rw [← cons_self_tail b]
   simp [psum,sum_univ_succ,tail]
 by_cases hex:∃ b, (∀ i, 1≤b i)∧P b
 · rcases hex with ⟨b,hp,hP⟩;exact ((show t3_P P=t3_P fun a=>(∀ i, 1≤a i)∧P a from t3_y fun a ha=>by by_cases h:P a <;> simp [ha,h]).trans_le (t3_m fun a ⟨ha,h⟩=>hu a b ha hp h hP)).trans_eq (by simp only [t3_P];rw [hg b hp,hs b hp hP])
 · simp only [t3_P];rw [t3_y (g:=fun _=>0) fun a ha=>by rw [ite_eq_right];exact fun hP=>hex ⟨a,ha,hP⟩,E_geom2_const];positivity
private lemma t3_8 {N:ℕ} [NeZero N] (t:ZMod N):∑ i, t3_e (t*i)=if t=0 then (N:ℂ) else 0:=by split_ifs with h <;> [simp [h,ZMod.card];exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)]
private lemma t3_9 {a b n:ℕ} (h:a+b=n) (x:t3_Z n):t3_e ((3:t3_Z n)^a*x)=t3_e (t3_p (by omega : b≤n) x):=by
 subst h;obtain ⟨r,rfl⟩:=ZMod.intCast_surjective x;rw [show (3:t3_Z (a+b))^a*(r:t3_Z (a+b))=((((3^a:ℕ):ℤ)*r:ℤ):t3_Z (a+b)) by push_cast;rfl];dsimp only [t3_e];rw [ZMod.stdAddChar_coe,map_intCast,ZMod.stdAddChar_coe];congr 1;have ha:(3:ℂ)^a≠0:=pow_ne_zero _ (by norm_num);have hb:(3:ℂ)^b≠0:=pow_ne_zero _ (by norm_num);rw [pow_add];push_cast;field_simp [ha,hb]
private lemma t3_J {N:ℕ} [NeZero N] (f:ZMod N->ℂ):∑ z, ‖𝓕 f z‖^2=(N:ℝ)*∑ Y, ‖f Y‖^2:=by
 let c:=starRingEnd ℂ;have hc (x:ZMod N):c (t3_e x)=t3_e (-x):=(by dsimp only [c,t3_e];rw [ZMod.stdAddChar_apply,← Circle.coe_inv_eq_conj,← AddChar.map_neg_eq_inv];rfl)
 apply Complex.ofReal_injective;push_cast;simp_rw [← Complex.mul_conj']
 calc ∑ z, 𝓕 f z*c (𝓕 f z)
   = ∑ z, (∑ Y, t3_e (-(Y*z))*f Y)*(∑ W, t3_e (W*z)*c (f W)):=sum_congr rfl fun _ _=>by simp only [ZMod.dft_apply,smul_eq_mul,map_sum,map_mul,hc,neg_neg]
  _ = ∑ Y, ∑ W, f Y*c (f W)*∑ z, t3_e ((W-Y)*z):=by simp_rw [sum_mul,mul_sum];rw [sum_comm];refine sum_congr rfl fun _ _=>?_;rw [sum_comm];exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul];ring
  _ = (N:ℂ)*∑ Y, f Y*c (f Y):=by rw [mul_sum];exact sum_congr rfl fun _ _=>by simp_rw [t3_8,sub_eq_zero];simp;ring
section
variable {m n:ℕ} (h:m≤n)
private lemma t3_Q:osc m n=t3_O m n h (syracProb n):=by simp [osc,dite_eq_left h,t3_O,t3_F,t3_p]
private lemma t3_V (G:(Fin m->ℕ)->ℂ):E_geom2C n (fun a=>G (fun i=>a (castLE h i)))=E_geom2C m G:=by
 have hd:=Nat.add_sub_of_le h;rw [← t3_d hd,t3_A m (n-m)];congr 1;funext u
 simp only [Function.comp_apply,show ∀ v:Fin (n-m)->ℕ, (fun i:Fin m=>append u v (Fin.cast hd.symm (castLE h i)))=u from fun _=>funext fun i=>by rw [show Fin.cast hd.symm (castLE h i)=castAdd (n-m) i from Fin.ext rfl,append_left],t3_C]
private lemma t3_H (G:(Fin m->ℕ)->ℝ):E_geom2 n (fun a=>G (fun i=>a (castLE h i)))=E_geom2 m G:=Complex.ofReal_injective (by simp only [← t3_R];exact t3_V h fun u=>(G u:ℂ))
private lemma t3_f (X:t3_Z n) {M:Type*} [AddCommMonoid M] (F:t3_Z n->M):∑ Y∈t3_F h (t3_p h X), F Y=∑ q:t3_Z (n-m), F (X+(3:t3_Z n)^m*(q.val:t3_Z n)):=by
 symm;have hp:3^m*3^(n-m)=3^n:=(by rw [← pow_add,Nat.add_sub_of_le h]);have hq (q:t3_Z (n-m)):3^m*q.val<3^n:=(by rw [← hp];exact Nat.mul_lt_mul_of_pos_left q.val_lt (by positivity))
 refine sum_bij (fun q _=>X+(3:t3_Z n)^m*(q.val:t3_Z n)) (fun q _=>?_) (fun a _ b _ he=>?_) (fun Y hY=>?_) (fun _ _=>rfl)
 · simp only [t3_F,mem_filter,mem_univ,true_and,map_add,map_mul,map_pow,map_natCast,map_ofNat (t3_p h) 3];rw [show (3:t3_Z m)^m=0 by have h0:=ZMod.natCast_self (3^m);push_cast at h0;exact h0,zero_mul,add_zero]
 · have hv:=congr_arg ZMod.val (show ((3^m*a.val:ℕ):t3_Z n)=((3^m*b.val:ℕ):t3_Z n) by push_cast;exact add_left_cancel he)
   rw [ZMod.val_natCast_of_lt (hq a),ZMod.val_natCast_of_lt (hq b)] at hv;exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^m) hv)
 · have h0:((Y-X).val:t3_Z m)=0:=(by rw [← ZMod.cast_eq_val];change t3_p h (Y-X)=0;rw [map_sub,(mem_filter.mp hY).2,sub_self])
   rcases (ZMod.natCast_eq_zero_iff (Y-X).val (3^m)).mp h0 with ⟨q,hq'⟩;refine ⟨(q:t3_Z (n-m)),mem_univ _,?_⟩
   rw [ZMod.val_natCast_of_lt (Nat.lt_of_mul_lt_mul_left (show 3^m*q<3^m*3^(n-m) by rw [← hq',hp];exact (Y-X).val_lt)),show (3:t3_Z n)^m*(q:t3_Z n)=Y-X by simpa [hq'] using ZMod.natCast_zmod_val (Y-X),add_sub_cancel]
private lemma t3_4 (Z:t3_Z m):(t3_F h Z).card=3^(n-m):=by obtain ⟨X,rfl⟩:=ZMod.castHom_surjective (pow_dvd_pow 3 h) Z;simpa [ZMod.card] using t3_f h X fun _=>(1:ℕ)
private lemma t3_5 {ι:Type*} (U:Finset ι) (f:ι->t3_Z n->ℝ):t3_O m n h (fun Y=>∑ p∈U, f p Y)≤∑ p∈U, t3_O m n h (f p):=by
 unfold t3_O;conv_rhs => rw [sum_comm]
 exact sum_le_sum fun _ _=>by rw [sum_comm,mul_sum,← sum_sub_distrib];exact abs_sum_le_sum_abs _ _
private lemma t3_L {g:t3_Z n->ℝ} (hg:∀ Y, 0≤g Y):t3_O m n h g≤2*∑ Y, g Y:=by
 unfold t3_O;refine (sum_le_sum fun _ _=>(abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hg _),abs_of_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _=>hg _))])).trans_eq ?_
 rw [sum_add_distrib,two_mul];congr 1;rw [← sum_fiberwise' univ (t3_p h) (fun Z=>((3:ℝ)^(n-m))⁻¹*∑ W∈t3_F h Z, g W)]
 simp_rw [Finset.sum_const,nsmul_eq_mul,t3_4 h,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,mul_inv_cancel₀ (by positivity : (3:ℝ)^(n-m)≠0),one_mul];exact sum_fiberwise univ (t3_p h) g
private lemma t3_D (g:t3_Z n->ℝ):(t3_O m n h g)^2≤∑ z∈univ.filter (fun z:t3_Z n=>¬(3^(n-m)∣z.val)), ‖𝓕 (fun Y=>(g Y:ℂ)) z‖^2:=by
 let d:=n-m;let v (Y:t3_Z n):ℝ:=((3:ℝ)^d)⁻¹*∑ W∈t3_F h (t3_p h Y), g W;let G (Y:t3_Z n):ℂ:=(g Y:ℂ);let H (Y:t3_Z n):ℂ:=G Y-(v Y:ℂ)
 have hv (z:t3_Z n):𝓕 (fun Y=>(v Y:ℂ)) z=if 3^d∣z.val then 𝓕 G z else 0:=by
  set c:ℂ:=((3:ℂ)^d)⁻¹;have hd:m+d=n:=Nat.add_sub_of_le h;set w:t3_Z d:=t3_p (by omega : d≤n) z;let e (x:t3_Z n):ℂ:=t3_e (-(x*z))
  simp only [ZMod.dft_apply,smul_eq_mul,v,G];push_cast;trans (c*∑ W, G W*∑ Y∈t3_F h (t3_p h W), e Y)
  · calc _ = c*∑ Y, ∑ W∈t3_F h (t3_p h Y), e Y*G W:=by rw [mul_sum];exact sum_congr rfl fun _ _=>by rw [mul_left_comm,mul_sum]
     _ = _:=by congr 1;simp only [t3_F,sum_filter];rw [sum_comm];exact sum_congr rfl fun W _=>by rw [mul_sum];exact sum_congr rfl fun Y _=>by rw [mul_ite,mul_zero,mul_comm (G W)];by_cases h1:t3_p h W=t3_p h Y <;> [rw [ite_eq_left h1,ite_eq_left h1.symm];rw [ite_eq_right h1,ite_eq_right (Ne.symm h1)]]
  · simp_rw [show ∀ W, ∑ Y∈t3_F h (t3_p h W), e Y=e W*if 3^d∣z.val then ((3^d:ℕ):ℂ) else 0 from fun W=>by
     rw [t3_f h W];simp only [← show (-w=0↔3^d∣z.val) by dsimp only [w];rw [neg_eq_zero,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]]
     rw [← t3_8 (-w),mul_sum];exact sum_congr rfl fun q _=>by
      dsimp only [e];rw [show -((W+(3:t3_Z n)^m*(q.val:t3_Z n))*z)=-(W*z)+(3:t3_Z n)^m*(-(z*(q.val:t3_Z n))) by ring,AddChar.map_add_eq_mul]
      refine congrArg (_*·) ?_;rw [t3_9 hd];refine congrArg t3_e ?_;rw [map_neg,map_mul,map_natCast,ZMod.natCast_zmod_val,← neg_mul]]
    split_ifs with h0
    · rw [mul_sum];exact sum_congr rfl fun _ _=>by dsimp only [c,e,G];push_cast;field_simp [pow_ne_zero d (by norm_num : (3:ℂ)≠0)]
    · simp
 calc (t3_O m n h g)^2 ≤ (3^n:ℝ)*∑ Y, ‖H Y‖^2:=by have h1:=sum_mul_sq_le_sq_mul_sq univ (fun _:t3_Z n=>(1:ℝ)) (fun Y=>|g Y-v Y|);simp [ZMod.card] at h1;exact h1.trans_eq (by simp [H,G,← Complex.ofReal_sub,Complex.norm_real,norm_eq_abs,sq_abs])
  _ = ∑ z, ‖𝓕 H z‖^2:=by simpa using (t3_J H).symm
  _ = ∑ z∈univ.filter (fun z:t3_Z n=>¬(3^d∣z.val)), ‖𝓕 G z‖^2:=by rw [sum_filter];exact sum_congr rfl fun z _=>by rw [show H=G-(fun Y=>(v Y:ℂ)) from rfl,map_sub,Pi.sub_apply,hv z];split_ifs <;> simp
end
private lemma t3_6 {m k n:ℕ} (a:m≤k) (b:k≤n):osc m n≤osc m k+osc k n:=by
 have h:=a.trans b;let c1:=((3:ℝ)^(n-k))⁻¹;let c2:=((3:ℝ)^(n-m))⁻¹;let s:=syracProb
 have hg {p q} (e:p≤q) (Z:t3_Z p):∑ Y∈t3_F e Z, s q Y=s p Z:=by unfold s syracProb;rw [← t3_E _ _ fun _ _=>t3_b _,← t3_H e];congr 1;funext u;simp only [sum_ite_eq,t3_F,mem_filter,mem_univ,true_and,show t3_p e (offsetRevZMod q q u)=offsetRevZMod p p (fun i=>u (castLE e i)) from (t3_g e u).trans (t3_t e u)]
 have hm {p q} (e:p≤q):osc p q=∑ Y, |s q Y-((3:ℝ)^(q-p))⁻¹*s p (t3_p e Y)|:=by simp only [osc,dite_eq_left e];exact sum_congr rfl fun _ _=>by rw [hg e]
 rw [hm h,hm a,hm b]
 have hd:∑ Y, |c1*s k (t3_p b Y)-c2*s m (t3_p a (t3_p b Y))|=∑ Z, |s k Z-((3:ℝ)^(k-m))⁻¹*s m (t3_p a Z)|:=by
  rw [← sum_fiberwise' univ (t3_p b) (fun Z=>|c1*s k Z-c2*s m (t3_p a Z)|)];refine sum_congr rfl fun Z _=>?_
  rw [Finset.sum_const,nsmul_eq_mul,t3_4 b Z,Nat.cast_pow,Nat.cast_ofNat,← abs_of_nonneg (by positivity : (0:ℝ)≤(3:ℝ)^(n-k)),← abs_mul,mul_sub];congr 1
  dsimp only [c1,c2];rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,show (3:ℝ)^(n-m)=(3:ℝ)^(n-k)*(3:ℝ)^(k-m) by rw [← pow_add,show n-k+(k-m)=n-m by omega],mul_inv,← mul_assoc,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
 rw [← hd,← sum_add_distrib];exact sum_le_sum fun Y _=>by rw [← RingHom.comp_apply,ZMod.castHom_comp,add_comm];simpa [c1,c2,sub_add_sub_cancel] using abs_add_le (s n Y-c1*s k (t3_p b Y)) (c1*s k (t3_p b Y)-c2*s m (t3_p h Y))
private lemma t3_7 {A C0:ℝ} {N:ℕ} (hA:0<A) (hC0:0<C0) (hN:20≤N) (hn:∀ n m, N≤m->m≤n->9*n≤10*m->osc m n≤C0*(m:ℝ)^(-A)):∃ C:ℝ, 0<C∧∀ n m, 1≤m->m≤n->osc m n≤C*(m:ℝ)^(-A):=by
 set q:=(20/21:ℝ)^A;have hq:0<1-q:=sub_pos.mpr (rpow_lt_one (by norm_num) (by norm_num) hA);set K:=C0/(1-q);have hp:0<K:=div_pos hC0 hq
 have hC:C0≤K:=(le_div_iff₀ hq).mpr (by nlinarith [show 0<q by dsimp [q];positivity]);have hK:C0+K*q=K:=(by dsimp [K];field_simp [hq.ne'];ring)
 have hm:∀ d m n, n-m=d->N≤m->m≤n->osc m n≤K*(m:ℝ)^(-A):=by
  intro d;induction d using Nat.strong_induction_on with | ind d ih=>
   intro m n hd hm h;by_cases h9:9*n≤10*m
   · exact (hn n m hm h h9).trans (by gcongr)
   · set w:=10*m/9;have h0:(0:ℝ)<m:=Nat.cast_pos.mpr (by omega);have hr:(21/20:ℝ)*m≤w:=(by linarith [show (21:ℝ)*m≤20*w by exact_mod_cast (by omega : 21*m≤20*w)])
     have hw:(w:ℝ)^(-A)≤q*(m:ℝ)^(-A):=(rpow_le_rpow_of_nonpos (by positivity) hr (by linarith)).trans_eq (by rw [mul_rpow (by positivity) (by positivity),rpow_neg_eq_inv_rpow,inv_div])
     linarith [t3_6 (show m≤w by omega) (show w≤n by omega),hn w m hm (by omega) (by omega),ih (n-w) (by omega) w n rfl (by omega) (by omega),t3_l hw hp.le,show C0*(m:ℝ)^(-A)+K*(q*(m:ℝ)^(-A))=K*(m:ℝ)^(-A) by linear_combination hK*(m:ℝ)^(-A)]
 refine ⟨max K (2*(N:ℝ)^A),hp.trans_le (le_max_left _ _),fun n m h1 h=>?_⟩;by_cases hN:N≤m
 · exact (hm (n-m) m n rfl hN h).trans (by gcongr;exact le_max_left _ _)
 · have h2:osc m n≤2:=(by have e:=t3_L h (t3_n (s:=n) fun _=>True);rw [t3_K] at e;simp [t3_P,E_geom2_const] at e;simpa [t3_Q h,t3_O,syracProb,t3_M,t3_P,t3_o] using e)
   have h0:(0:ℝ)<N:=(by positivity);exact (h2.trans_eq (show (2:ℝ)=2*(N:ℝ)^A*(N:ℝ)^(-A) by rw [mul_assoc,← rpow_add h0,add_neg_cancel,rpow_zero,mul_one])).trans ((t3_l (rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.le_of_not_le hN) (by linarith)) (by positivity)).trans (t3_r (le_max_right _ _) (by positivity)))
private lemma t3_X {s n} (P:(Fin s->ℕ)->Prop) [DecidablePred P] (z:t3_Z n):𝓕 (fun Y=>(t3_M P Y:ℂ)) z=E_geom2C s (fun u=>if P u then t3_e (-(z*t3_o s n u)) else 0):=by
 simp only [ZMod.dft_apply,smul_eq_mul,t3_M,t3_P];simp_rw [← t3_R,← t3_S]
 rw [← t3_U univ _ fun _ _=>⟨1,fun _=>by rw [norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul];split_ifs <;> simp⟩]
 congr 1;funext u;by_cases hp:P u
 · rw [sum_eq_single (t3_o s n u) (fun _ _ h=>by simp [h.symm]) (by simp)];simp [hp,mul_comm z]
 · simp [hp]
private lemma t3_Y {s n m l:ℕ} (hs:s≤m) (h:m≤n) (P:(Fin s->ℕ)->Prop) [DecidablePred P] (z:t3_Z n) (hz:¬(3^(n-m)∣z.val)):
    ∃ (d:ℕ) (z':t3_Z d), m-s≤d∧1≤d∧¬(3∣z'.val)∧E_geom2C n (fun a=>if P (fun i=>a (castLE (hs.trans h) i))∧psum a s=l then t3_e (-(z*t3_o n n a)) else 0)=E_geom2C s (fun u=>if P u∧psum u s=l then t3_e (-(z*t3_o s n u)) else 0)*syracChar d z':=by
 obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (hs.trans h);let Z:=t3_Z (s+t);set j:=z.val.factorization 3;set q:=z.val/3^j
 have hq:3^j*q=z.val:=Nat.ordProj_mul_ordCompl_eq_self z.val 3;have h3:¬(3∣q):=Nat.not_dvd_ordCompl Nat.prime_three fun h0=>hz (h0 ▸ dvd_zero _)
 have hj:j<s+t-m:=(by by_contra hge;exact hz ((pow_dvd_pow 3 (by omega)).trans (Nat.ordProj_dvd z.val 3)))
 obtain ⟨d,hd⟩:∃ d, d=t-j:=⟨t-j,rfl⟩;have h1:1≤d:=(by omega);have ht:d≤t:=(by omega);have hi:(s+j)+d=s+t:=(by omega);obtain ⟨z',hz'⟩:∃ z':t3_Z d, z'=(q:t3_Z d)*((2:t3_Z d)⁻¹)^l:=⟨_,rfl⟩
 have h0:¬(3∣z'.val):=fun h3'=>by
  let f:=ZMod.castHom (dvd_pow_self 3 (by omega) : 3∣3^d) (ZMod 3);have hf:=congr_arg f (show (2:t3_Z d)^l*z'=q by rw [hz',mul_left_comm,← mul_pow,t3_v,one_pow,mul_one])
  rw [map_mul,map_natCast,show f z'=0 by dsimp only [f];rw [ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff];exact h3',mul_zero] at hf;exact h3 ((ZMod.natCast_eq_zero_iff q 3).mp hf.symm)
 refine ⟨d,z',by omega,h1,h0,?_⟩;rw [t3_A s t,mul_comm,← t3_S];congr 1;funext u;simp only [append_left',t3_a u _ le_rfl];by_cases hp:P u∧psum u s=l
 · simp only [hp];rw [mul_comm,syracChar,← t3_V ht (fun w=>t3_e (-(z'*t3_o d d w))),← t3_S];congr 1;funext v
   have ho:t3_o (s+t) (s+t) (append u v)=t3_o s (s+t) u+(3:Z)^s*(2⁻¹)^psum u s*t3_o t (s+t) v:=by
    simp only [t3_o,offsetRevZMod,sum_univ_add,val_castAdd,val_natAdd,mul_sum]
    refine congrArg₂ (·+·) (sum_congr rfl fun i _=>by rw [t3_a u v (show i.1+1≤s by omega)]) (sum_congr rfl fun r _=>?_)
    rw [show s+r.1+1=s+(r.1+1) by omega,show psum (append u v) (s+(r.1+1))=psum u s+psum v (r.1+1) by simp [psum,sum_univ_add,show ∀ i:Fin s, i.1<s+(r.1+1) from fun i=>by omega,add_lt_add_iff_left],pow_add (3:Z),pow_add ((2:Z)⁻¹)];ring
   rw [ho,hp.2,mul_add,neg_add,AddChar.map_add_eq_mul];refine congrArg (_*·) ?_;have he:z=(3:Z)^j*(q:Z):=(by simpa [← hq] using (ZMod.natCast_zmod_val z).symm)
   rw [show -(z*((3:Z)^s*(2⁻¹)^l*t3_o t (s+t) v))=(3:Z)^(s+j)*(-((q:Z)*(2⁻¹)^l*t3_o t (s+t) v)) by rw [he,pow_add (3:Z)];ring]
   dsimp only [Z];rw [t3_9 hi,map_neg,map_mul,map_mul,map_natCast,map_pow,t3_c,t3_g,t3_t ht v,← hz']
 · simp [hp,t3_C]
private lemma t3_z (k:ℕ) (u:Fin (k+1)->ℕ):t3_N (k+1) u=2^u (last k)*t3_N k (u ∘ castSucc)+3^k:=by
 unfold t3_N;rw [sum_univ_castSucc,val_last,Nat.sub_self,pow_zero,mul_one,mul_sum];congr 1;refine sum_congr rfl fun i _=>?_;have:=t3_k u (show i.1+1≤k by omega);have hp:psum u (k+1)=psum u k+u (last k):=t3_s u (Nat.lt_succ_self k);rw [val_castSucc,hp,t3_q u le_rfl,t3_q u (by omega),show psum u k+u (last k)-psum u (i.1+1)=u (last k)+(psum u k-psum u (i.1+1)) by omega,pow_add];ring
private lemma t3_T:∀ (s:ℕ) (u v:Fin s->ℕ), (∀ i, 1≤u i)->(∀ i, 1≤v i)->psum u s=psum v s->t3_N s u=t3_N s v->u=v
 | 0,_,_,_,_,_,_=>funext fun i=>i.elim0
 | 1,u,v,_,_,hs,_=>funext fun i=>by rw [Subsingleton.elim i 0];simpa [psum] using hs
 | k+2,u,v,hu,hv,hs,ho=>by
  have od (w:Fin (k+1)->ℕ) (hw:∀ i, 1≤w i):Odd (t3_N (k+1) w):=by rw [t3_z];exact ((even_two.pow_of_ne_zero (by have:=hw (last k);omega)).mul_right _).add_odd ((by decide : Odd 3).pow)
  have h2 {a b x y:ℕ} (hx:Odd x) (hy:Odd y) (h:2^a*x=2^b*y):a=b∧x=y:=by
   wlog hab:a≤b generalizing a b x y
   · exact (this hy hx h.symm (by omega)).imp Eq.symm Eq.symm
   have h':x=2^(b-a)*y:=Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^a) (by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hab];exact h)
   have he:a=b:=by_contra fun hne=>Nat.not_even_iff_odd.mpr hx (h' ▸ (even_two.pow_of_ne_zero (by omega)).mul_right y);exact ⟨he,by simpa [he] using h'⟩
  rw [t3_z (k+1) u,t3_z (k+1) v] at ho;obtain ⟨hl,ho'⟩:=h2 (od _ fun i=>hu i.castSucc) (od _ fun i=>hv i.castSucc) (Nat.add_right_cancel ho)
  have hp (w:Fin (k+2)->ℕ):psum w (k+2)=psum (w ∘ castSucc) (k+1)+w (last (k+1)):=(by rw [t3_s w (Nat.lt_succ_self _),t3_q w le_rfl];rfl)
  have hi:=t3_T (k+1) (u ∘ castSucc) (v ∘ castSucc) (fun i=>hu i.castSucc) (fun i=>hv i.castSucc) (by linarith [hp u,hp v]) ho';funext i;exact lastCases hl (congr_fun hi) i
private lemma t3_h {C:ℝ} {n s l:ℕ} (hC:100≤C) (hn:2≤n) (hsn:s≤n) (hl:(l:ℝ)≤(n:ℝ)*(log 3/log 2)-(98/100:ℝ)*(C^2*log n)) {u v:Fin s->ℕ} (hu:∀ i, 1≤u i) (hv:∀ i, 1≤v i) (u1:t3_G C n s u) (v1:t3_G C n s v) (u2:psum u s=l) (v2:psum v s=l) (ho:t3_o s n u=t3_o s n v):u=v:=by
 have hlt (w) (hg:t3_G C n s w) (hw:psum w s=l):t3_N s w<3^n:=by
  have hp:(0:ℝ)<n:=(by positivity);have hln:0≤log n:=log_nonneg (Nat.one_le_cast.mpr (by omega))
  set R:=log 3/log 2;set L:=C^2*log n;have hLp:0≤L:=(by dsimp [L];positivity);have hR:R<17/10:=t3_3.trans (by norm_num)
  have hL:(C+3)*log n≤(11/100:ℝ)*L:=(by dsimp [L];rw [← mul_assoc];exact t3_r (by nlinarith) hln);let f (r:Fin s):ℝ:=((3^r.1*2^(psum w s-psum w (r.1+1)):ℕ):ℝ)
  have ht (r):f r≤(3:ℝ)^n*((n:ℝ)*n)⁻¹:=by
   set j:=r.1+1;have hm:=t3_k w (show j≤s by omega);have h1:C*√((j:ℝ)*log n)≤3/10*j+5/6*L:=(by have h3:=sq_nonneg (3*√(j:ℝ)-5*(C*√(log n)));rw [show (3*√(j:ℝ)-5*(C*√(log n)))^2=9*(√(j:ℝ))^2-30*(C*(√(j:ℝ)*√(log n)))+25*(C^2*(√(log n))^2) by ring,sq_sqrt (Nat.cast_nonneg j),sq_sqrt hln] at h3;rw [sqrt_mul (Nat.cast_nonneg j)];dsimp [L];linarith)
   have hJ:(j:ℝ)*R+((psum w s:ℝ)-psum w j)≤n*R-3*log n:=(by have ha:=(abs_le.mp (hg.1 j (by omega) (by omega))).1;rw [mul_add] at ha;have hs:(psum w s:ℝ)≤n*R-98/100*L:=(by rwa [hw]);linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) (by linarith : R-17/10≤0)])
   have hj:=t3_r hJ t3_2.le;dsimp only [R] at hj;rw [add_mul,mul_assoc,div_mul_cancel₀ _ t3_2.ne'] at hj
   conv at hj => rhs;rw [sub_mul,mul_assoc,div_mul_cancel₀ _ t3_2.ne']
   calc f r ≤ (3:ℝ)^j*(2:ℝ)^(psum w s-psum w j):=by dsimp [f];push_cast;exact t3_r (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ = exp ((j:ℝ)*log 3+((psum w s:ℝ)-psum w j)*log 2):=by rw [t3_x (by norm_num),t3_x (by norm_num),Nat.cast_sub hm,← exp_add]
    _ ≤ exp (n*log 3-2*log n):=exp_le_exp.mpr (by nlinarith [log_two_gt_d9])
    _ = (3:ℝ)^n*((n:ℝ)*n)⁻¹:=by rw [sub_eq_add_neg,exp_add,← t3_x (by norm_num),exp_neg,two_mul,exp_add,exp_log hp]
  exact_mod_cast (calc ((t3_N s w:ℕ):ℝ) = ∑ r, f r:=by simp [t3_N,f]
   _ ≤ (n:ℝ)*((3:ℝ)^n*((n:ℝ)*n)⁻¹):=(sum_le_sum fun r _=>ht r).trans (by simp;gcongr)
   _ = (3:ℝ)^n/n:=by field_simp [hp.ne']
   _ < (3:ℝ)^n:=div_lt_self (by positivity) (Nat.one_lt_cast.mpr (by omega)))
 have hz (w:Fin s->ℕ):((t3_N s w:ℕ):t3_Z n)=(2:t3_Z n)^psum w s*t3_o s n w:=by
  simp only [t3_N,t3_o,offsetRevZMod];push_cast;rw [mul_sum];refine sum_congr rfl fun r _=>?_;rw [mul_left_comm];congr 1
  conv_rhs => rw [← Nat.sub_add_cancel (t3_k w (show r.1+1≤s by omega))]
  rw [pow_add,mul_assoc,← mul_pow,t3_v,one_pow,mul_one]
 have h1:=congr_arg ZMod.val (show ((t3_N s u:ℕ):t3_Z n)=((t3_N s v:ℕ):t3_Z n) by rw [hz,hz,u2,v2,ho]);rw [ZMod.val_natCast_of_lt (hlt u u1 u2),ZMod.val_natCast_of_lt (hlt v v1 v2)] at h1;exact t3_T s u v hu hv (u2.trans v2.symm) h1
open Classical in
private lemma t3_a0 {C:ℝ} {n:ℕ} (hC:100≤C) (hn:3≤n):t3_P (fun a=>¬t3_G C n n a)≤4*(n:ℝ)*(n:ℝ)^(-(C/32)):=by
 have hp:(0:ℝ)<n:=(by positivity);have h1l:1≤log n:=t3_1 hn;have hCp:0≤C:=(by linarith);have hln:0≤log n:=(by linarith);set X:=C*log n;set D:=(n:ℝ)^(-(C/32));have hX:0≤X:=(by dsimp [X];positivity)
 have hc (r:ℕ) (hr:1≤r) (t:ℝ) (h1:X≤t) (h2:X≤t^2/(r:ℝ)):t3_P (fun u:Fin r->ℕ=>t≤|(psum u r:ℝ)-2*r|)≤2*D:=(geom2_chernoff r hr t (hX.trans h1)).trans <| by rw [show D=exp (-(1/32:ℝ)*X) by dsimp [D,X];rw [rpow_def_of_pos hp];congr 1;ring];exact t3_l (exp_le_exp.mpr (by linarith [le_min h2 h1])) (by norm_num)
 let L (r:ℕ):=C*(√((r:ℝ)*log n)+log n);let Q1 (i:Fin n) (a:Fin n->ℕ):=L (i.1+1)≤|(psum a (i.1+1):ℝ)-2*((i.1+1:ℕ):ℝ)|
 let Q2 (i:Fin n) (a:Fin n->ℕ):=X≤|(a i:ℝ)-2|;let f (i:Fin n) (a:Fin n->ℕ):ℝ:=(if Q1 i a then 1 else 0)+(if Q2 i a then 1 else 0)
 have hf (i a):0≤f i a:=add_nonneg (t3_i _) (t3_i _)
 have h1 (i a) (hq:Q1 i a∨Q2 i a):(1:ℝ)≤∑ j, f j a:=le_trans (b:=f i a) (hq.elim (fun h=>by dsimp [f];rw [ite_eq_left h];linarith [t3_i (Q2 i a)]) (fun h=>by dsimp [f];rw [ite_eq_left h];linarith [t3_i (Q1 i a)])) (single_le_sum (fun j _=>hf j a) (mem_univ i))
 refine (show t3_P (fun a=>¬t3_G C n n a)≤∑ i:Fin n, E_geom2 n (f i) by
  rw [← t3_E univ f fun i _=>⟨2,fun a=>by rw [abs_of_nonneg (hf i a)];dsimp [f];split_ifs <;> norm_num⟩]
  refine E_geom2_mono (fun _=>t3_i _) (fun a=>?_) ⟨(n:ℝ)*2,fun a=>(sum_le_sum (g:=fun _=>2) fun i _=>by dsimp [f];split_ifs <;> norm_num).trans (by simp)⟩
  split_ifs with h
  · rcases not_and_or.mp h with h1' | h2
    · push Not at h1';rcases h1' with ⟨r,hr1,hrn,hgt⟩;let i:Fin n:=⟨r-1,by omega⟩;exact h1 i a (Or.inl (by dsimp [Q1];rw [show i.1+1=r by dsimp [i];omega];exact hgt.le))
    · push Not at h2;rcases h2 with ⟨i,hgt⟩;exact h1 i a (Or.inr ((show X≤(a i:ℝ)-2 by dsimp [X];linarith).trans (le_abs_self _)))
  · exact sum_nonneg fun j _=>hf j a).trans ((sum_le_sum (g:=fun _=>4*D) fun i _=>?_).trans (by simp;exact le_of_eq (by ring)))
 rw [show E_geom2 n (f i)=t3_P (Q1 i)+t3_P (Q2 i) from E_geom2_add (t3_b _) (t3_b _)];refine (add_le_add (?_ : t3_P (Q1 i)≤2*D) (?_ : t3_P (Q2 i)≤2*D)).trans_eq (by ring)
 · simp only [Q1,t3_P];set r:=i.1+1;have hn':r≤n:=(by omega);simp_rw [show ∀ a, psum a r=psum (fun j=>a (castLE hn' j)) r from fun a=>(t3_j hn' a le_rfl).symm]
   rw [t3_H hn' (fun u=>if L r≤|(psum u r:ℝ)-2*r| then 1 else 0)];refine hc r (by omega) (L r) (by dsimp [L,X];gcongr;linarith [sqrt_nonneg ((r:ℝ)*log n)]) ?_;rw [le_div_iff₀ (by positivity)]
   have hr:(0:ℝ)≤r*log n:=(by positivity)
   calc X*r ≤ C^2*(r*log n):=by dsimp [X];rw [mul_assoc,mul_comm (log n)];exact t3_r (by nlinarith) hr
    _ ≤ L r^2:=by rw [← sq_sqrt hr,← mul_pow];exact pow_le_pow_left₀ (by positivity) (by dsimp [L];gcongr;linarith) 2
 · simp only [Q2,t3_P];rw [t3_I i (fun x=>if X≤|(x:ℝ)-2| then 1 else 0)];simp_rw [show ∀ b:Fin 1->ℕ, (b 0:ℝ)-2=(psum b 1:ℝ)-2*((1:ℕ):ℝ) from fun b=>by simp [psum]]
   exact hc 1 le_rfl X le_rfl (by have hx:1≤X:=(by dsimp [X];nlinarith);simp;nlinarith)

theorem prop_1_14 (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 1 ≤ m → m ≤ n → osc m n ≤ C * (m : ℝ) ^ (-A) := by
 classical
 set C:=max (100:ℝ) (32*(A+4));have hC:100≤C:=le_max_left _ _;have hCA:32*(A+4)≤C:=le_max_right _ _;have hP:0≤C:=(by linarith);have h0:C≠0:=(by linarith);set B':=A+3+C^2/2
 obtain ⟨E',hE',hF⟩:=prop_1_17 B' (by dsimp [B'];positivity);obtain ⟨M0,hM0⟩:=Filter.eventually_atTop.mp ((isLittleO_log_rpow_atTop one_pos).bound (by positivity : (0:ℝ)<(1/(20*C))^2))
 set N:=max 100 ⌈M0⌉₊;set K:=E'*(20:ℝ)^B';set D:=2*K+8;have hKp:0<K:=(by dsimp [K];positivity);have hDp:0<D:=(by dsimp [D];positivity)
 refine t3_7 (C0:=D) (N:=N) hA hDp ((by decide : 20≤100).trans (le_max_left _ _)) fun n m hN h h9=>?_
 have hm0:100≤m:=(le_max_left _ _).trans hN;have hn0:=hm0.trans h;have hp:(0:ℝ)<n:=(by positivity);have hn1:(1:ℝ)≤n:=Nat.one_le_cast.mpr (by omega)
 have h1l:1≤log n:=t3_1 (by omega);have hl:0≤log n:=(by linarith);have hb:=hM0 n ((Nat.le_ceil M0).trans (by exact_mod_cast (le_max_right _ _).trans (hN.trans h)))
 rw [rpow_one,norm_of_nonneg hl,norm_of_nonneg hp.le] at hb;set L:=C^2*log n;have hL:0≤L:=(by dsimp [L];positivity)
 have hT:L≤(1/400:ℝ)*n:=(t3_l hb (sq_nonneg C)).trans_eq (by field_simp [h0];ring)
 have hd:C*(√((n:ℝ)*log n)+log n)<(8/100:ℝ)*n:=(by have e:C*√((n:ℝ)*log n)≤(1/20:ℝ)*n:=le_of_sq_le_sq (by rw [mul_pow,sq_sqrt (by positivity),mul_left_comm];exact (t3_l hT hp.le).trans_eq (by ring)) (by positivity);rw [mul_add];linarith [t3_r (by nlinarith : C≤C^2) hl])
 set R:=log 3/log 2;have hg:(15/10:ℝ)<R:=(lt_div_iff₀ t3_2).mpr (by nlinarith [log_three_gt_d9,log_two_lt_d9]);have hr:R<16/10:=t3_3
 set T:=(n:ℝ)*R-L;have hT0:0<T:=(by dsimp [T];nlinarith);have hT1:T<(16/10:ℝ)*n:=(by dsimp [T];nlinarith);let O:=t3_O m n h
 let E:=t3_G C n n;let P (k:Fin n) (u:Fin (k.1+1)->ℕ):=t3_G C n (k.1+1) u∧(psum u k.1:ℝ)≤T;let F (k:Fin n) (l:ℕ) (a:Fin n->ℕ):=P k (fun i=>a (castLE k.2 i))∧psum a (k.1+1)=l
 let I:=univ.filter fun k:Fin n=>20*(k.1+1)≤17*n;let J:Finset ℕ:=(range (2*n)).filter fun l:ℕ=>T<(l:ℝ)∧(l:ℝ)≤(n:ℝ)*R-(98/100:ℝ)*L
 let S:=I ×ˢ J;let G (a:Fin n->ℕ):=∃ k∈I, ∃ l∈J, F k l a;let B:=K*(n:ℝ)^(-A-3);have hB:0≤B:=(by dsimp [B,K];positivity)
 have he (a) (he:E a):G a:=by
  have h0:T<psum a n:=(by linarith [(abs_le.mp (he.1 n (by omega) le_rfl)).1]);have hx:∃ r, T<(psum a r:ℝ):=⟨n,h0⟩;set r:=Nat.find hx
  have hr:0<r:=Nat.pos_of_ne_zero fun e=>by have h':T<(psum a r:ℝ):=Nat.find_spec hx;rw [e] at h';simp [psum] at h';linarith
  have hk:r-1<n:=(by have:=Nat.find_min' hx h0;omega);let k:Fin n:=⟨r-1,hk⟩;set w:=psum a (k.1+1)
  have h1:(psum a k.1:ℝ)≤T:=le_of_not_gt (Nat.find_min hx (by dsimp [k];omega));have h2:T<(w:ℝ):=(by simpa [w,k,Nat.sub_add_cancel hr] using Nat.find_spec hx)
  have hb:20*(k.1+1)≤17*n:=(by by_contra e;have:(84:ℝ)*n≤100*k.1:=(by exact_mod_cast (by omega : 84*n≤100*k.1));have h3:C*(√((k.1:ℝ)*log n)+log n)≤C*(√((n:ℝ)*log n)+log n):=(by gcongr);linarith [(abs_le.mp (he.1 k.1 (by omega) hk.le)).1])
  have hu:(w:ℝ)≤n*R-(98/100:ℝ)*L:=(by have:=t3_r (by nlinarith : 2+C≤(2/100:ℝ)*C^2) hl;rw [mul_assoc] at this;dsimp [T,L] at *;linarith [he.2 k,show (w:ℝ)=psum a k.1+a k by exact_mod_cast t3_s a hk])
  refine ⟨k,by simp [I,hb],w,mem_filter.mpr ⟨mem_range.mpr (by exact_mod_cast (by push_cast;dsimp [T] at hT1;linarith : (w:ℝ)<((2*n:ℕ):ℝ))),h2,hu⟩,⟨⟨fun r hr1 hrs=>by rw [t3_j k.2 a hrs];exact he.1 r hr1 (hrs.trans k.2),fun i=>he.2 (castLE k.2 i)⟩,by rw [t3_j k.2 a (Nat.le_succ _)];exact h1⟩,rfl⟩
 have hs:osc m n≤O (t3_M G)+2*t3_P (fun a=>¬E a):=by
  rw [t3_Q h,show syracProb n=fun Y=>t3_M G Y+t3_M (fun a=>¬G a) Y from funext fun Y=>by simp only [syracProb,t3_M,t3_P];rw [← E_geom2_add (t3_b _) (t3_b _)];congr 1;funext a;by_cases g:G a <;> by_cases y:t3_o n n a=Y <;> simp [g,y]]
  have h2:=t3_5 h (univ : Finset Bool) (fun b=>cond b (t3_M G) (t3_M (fun a=>¬G a)));simp only [Fintype.sum_bool] at h2;refine h2.trans (add_le_add le_rfl ((t3_L h (t3_n _)).trans ?_));rw [t3_K];gcongr;exact t3_m fun a h' hE=>h' (he a hE)
 have hp':t3_M G=fun Y=>∑ p∈S, t3_M (F p.1 p.2) Y:=funext fun Y=>by
  simp only [t3_M,t3_P];rw [← t3_E S _ fun _ _=>t3_b _];congr 1;funext a;by_cases hy:t3_o n n a=Y
  · by_cases hg:G a
    · rcases hg with ⟨i,hi,j,hj,h0⟩;have hp0:=mk_mem_product hi hj
      have hb (p) (hp:p∈S) (hF:F p.1 p.2 a):(psum a p.1.1:ℝ)≤T∧T<psum a (p.1.1+1):=⟨by simpa [t3_j p.1.2 a (Nat.le_succ _)] using hF.1.2,by rw [hF.2];exact (mem_filter.mp (mem_product.mp hp).2).2.1⟩
      have hl' (u v:Fin n) (hu:T<(psum a (u.1+1):ℝ)) (hv:(psum a v.1:ℝ)≤T):v.1 ≤ u.1:=(by by_contra e;linarith [show (psum a (u.1+1):ℝ)≤psum a v.1 by exact_mod_cast t3_k a (by omega)])
      rw [ite_eq_left ⟨hy,i,hi,j,hj,h0⟩,sum_eq_single (i,j) (fun p hp hne=>by rw [ite_eq_right];rintro ⟨_,hf⟩;have ⟨a1,a2⟩:=hb p hp hf;have ⟨b1,b2⟩:=hb (i,j) hp0 h0;have hk:p.1=i:=Fin.ext (le_antisymm (hl' i p.1 b2 a1) (hl' p.1 i a2 b1));exact hne (Prod.ext hk (by rw [← hf.2,hk,h0.2]))) (fun h'=>(h' hp0).elim),ite_eq_left ⟨hy,h0⟩]
    · rw [ite_eq_right fun e=>hg e.2,eq_comm];exact sum_eq_zero fun p hp=>ite_eq_right fun e=>hg ⟨p.1,(mem_product.mp hp).1,p.2,(mem_product.mp hp).2,e.2⟩
  · simp [hy]
 have hK:∀ p∈S, O (t3_M (F p.1 p.2))≤B:=by
  rintro ⟨k,l⟩ hps;rcases mem_product.mp hps with ⟨hk,hl'⟩;have h2:=(mem_filter.mp hk).2;rcases (mem_filter.mp hl').2 with ⟨h1',h3'⟩;dsimp only at h2 h1' h3'
  let q:t3_Z n->ℝ:=t3_M fun u=>P k u∧psum u (k.1+1)=l;let U:=univ.filter fun z:t3_Z n=>¬(3^(n-m)∣z.val);set M:=K*(n:ℝ)^(-B')
  have hq:(O (t3_M (F k l)))^2≤M^2*((3:ℝ)^n*∑ y, (q y)^2):=
   calc _ ≤ ∑ z∈U, ‖𝓕 (fun Y=>(t3_M (F k l) Y:ℂ)) z‖^2:=t3_D h _
    _ ≤ ∑ z∈U, M^2*‖𝓕 (fun y=>(q y:ℂ)) z‖^2:=by
      refine sum_le_sum fun z hz=>?_;dsimp only [F,q];rw [t3_X,t3_X];obtain ⟨d,z',hmd,hd1,hz3,hf⟩:=t3_Y (by omega) h (P k) z (mem_filter.mp hz).2
      rw [hf,norm_mul,mul_pow,mul_comm (‖_‖^2)];gcongr;have hd':(n:ℝ)/20≤d:=(div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : n≤d*20))
      exact (hF d hd1 z' hz3).trans <| (t3_l (rpow_le_rpow_of_nonpos (by positivity) hd' (by dsimp [B'];linarith [sq_nonneg C])) hE'.le).trans_eq (by rw [div_rpow hp.le (by norm_num),rpow_neg (by norm_num : (0:ℝ)≤20),div_inv_eq_mul];dsimp [M,K];ring)
    _ ≤ ∑ z, M^2*‖𝓕 (fun y=>(q y:ℂ)) z‖^2:=sum_le_univ_sum_of_nonneg fun _=>by positivity
    _ = M^2*((3:ℝ)^n*∑ y, (q y)^2):=by rw [← mul_sum,t3_J];simp [Complex.norm_real,norm_eq_abs,sq_abs]
  have hr':(3:ℝ)^n*∑ y, (q y)^2≤(n:ℝ)^(C^2):=by
   have hl'':∀ y, q y≤((2:ℝ)⁻¹)^l:=fun _=>t3_u (fun _ _ hu hv a1 a2=>t3_h hC (by omega) k.2 h3' hu hv a1.2.1.1 a2.2.1.1 a1.2.2 a2.2.2 (a1.1.trans a2.1.symm)) fun _ _ a1=>a1.2.2
   have hs':∑ y, q y≤1:=(by dsimp [q];rw [t3_K];exact (t3_m fun _ _=>trivial).trans_eq (by simp [t3_P,E_geom2_const]))
   have h2':∑ y, (q y)^2≤((2:ℝ)⁻¹)^l:=(sum_le_sum (g:=fun y=>((2:ℝ)⁻¹)^l*q y) fun y _=>by rw [sq];exact t3_r (hl'' y) (t3_n _ _)).trans <| by rw [← mul_sum];simpa using t3_l hs' (by positivity : (0:ℝ)≤((2:ℝ)⁻¹)^l)
   refine (t3_l h2' (by positivity)).trans ?_;rw [inv_pow,t3_x (by norm_num),t3_x (by norm_num),← exp_neg,← exp_add,rpow_def_of_pos hp]
   apply exp_le_exp.mpr;have e:=mul_lt_mul_of_pos_right h1' t3_2;dsimp only [T,R] at e;rw [sub_mul,mul_assoc,div_mul_cancel₀ _ t3_2.ne'] at e;nlinarith [log_two_lt_d9,show log n*C^2=L by dsimp [L];ring]
  refine le_of_sq_le_sq ((hq.trans (t3_l hr' (sq_nonneg M))).trans_eq ?_) hB
  have he':((n:ℝ)^(-B'))^2*(n:ℝ)^(C^2)=((n:ℝ)^(-A-3))^2:=(by rw [← rpow_two ((n:ℝ)^(-B')),← rpow_two ((n:ℝ)^(-A-3)),← rpow_mul hp.le,← rpow_mul hp.le,← rpow_add hp];congr 1;dsimp [B'];ring)
  dsimp [M,B];linear_combination K^2*he'
 have hG:O (t3_M G)≤2*K*(n:ℝ)^(-A):=by
  have hc:(S.card:ℝ)≤(n:ℝ)*(2*n):=(by exact_mod_cast (show S.card≤n*(2*n) by rw [card_product];exact Nat.mul_le_mul ((card_filter_le _ _).trans (by simp)) ((card_filter_le _ _).trans (by simp))));rw [hp']
  calc _ ≤ (S.card:ℝ)*B:=(t3_5 h S fun p=>t3_M (F p.1 p.2)).trans ((sum_le_sum hK).trans (by simp))
   _ ≤ ((n:ℝ)*(2*n))*B:=by gcongr
   _ = 2*K*(n:ℝ)^(-A-1):=by dsimp [B];rw [show (n:ℝ)*(2*n)*(K*(n:ℝ)^(-A-3))=2*K*((n:ℝ)^2*(n:ℝ)^(-A-3)) by ring,← rpow_two,← rpow_add hp];congr 2;ring
   _ ≤ _:=by gcongr;linarith
 have hE:t3_P (fun a=>¬E a)≤4*(n:ℝ)^(-A):=by
  calc _ ≤ 4*(n:ℝ)*(n:ℝ)^(-(C/32)):=t3_a0 hC (by omega)
   _ = 4*(n:ℝ)^(1-C/32):=by rw [mul_assoc,sub_eq_add_neg,rpow_add hp,rpow_one]
   _ ≤ _:=t3_l (rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by norm_num)
 have hn:=rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast h : (m:ℝ)≤n) (by linarith : -A≤0)
 calc osc m n ≤ D*(n:ℝ)^(-A):=by dsimp [D];rw [add_mul];linarith
  _ ≤ D*(m:ℝ)^(-A):=by gcongr
end
end Collatz.P.S0019Aux
namespace Collatz.P.S0019Aux
noncomputable section
section
open Finset Real Filter
open scoped Classical
local notation "V"=>ℝ
local notation "U"=>ℕ
local notation "H"=>E_geom2
local notation "lp"=>logProb
local notation "lw"=>logWeight
local notation "vv"=>valVec
local notation "ps"=>psum
local notation "oz"=>offsetZMod
local notation "rv"=>offsetRevZMod
local notation "pt"=>passTime
local notation "pl"=>passLoc
local notation "sp"=>syracProb
local notation "zm"=>ZMod
local notation "ax"=>alpha
local notation "sy"=>syr
local notation "Fs"=>Finset
local notation "fc"=>Fin.cons
local notation "fl"=>Fin.last
local notation "k1"=>mem_filter.mp
local notation "k2"=>mem_filter.mpr
local notation "al1"=>abs_le.mp
local notation "in2"=>inv_nonneg.mpr
local notation "ncp"=>Nat.cast_pos.mpr
local notation "ele"=>exp_le_exp.mpr
local notation "iaa"=>Function.iterate_add_apply
local notation "isa"=>Function.iterate_succ_apply'
local notation "ll2"=>lt_of_lt_of_le
local notation "sc"=>sum_congr
local notation "ss"=>sum_le_sum
local notation "lli"=>log_le_log_iff
local notation "lg"=>log_le_log
local notation "ld"=>log_div
local notation "lm"=>log_mul
local notation "lr"=>log_rpow
local notation "lpw"=>log_pow
local notation "asl"=>abs_sub_le
local notation "ass"=>abs_sum_le_sum_abs
local notation "aon"=>abs_of_nonneg
local notation "aop"=>abs_of_pos
local notation "dld"=>div_le_div₀
local notation "dli"=>div_le_iff₀
local notation "ldi"=>le_div_iff₀
local notation "mli"=>mul_inv_le_iff₀
local notation "imd"=>inv_mul_eq_div
local notation "ia"=>inv_anti₀
local notation "rdp"=>rpow_def_of_pos
local notation "rnc"=>rpow_natCast
local notation "rm"=>rpow_mul
local notation "mn"=>mul_nonneg
local notation "ca"=>congrArg
local notation "ms"=>mul_sum
local notation "ma"=>mul_assoc
local notation "mc2"=>mul_comm
local notation "mlc"=>mul_left_comm
local notation "ssd"=>sum_sub_distrib
local notation "pa"=>pow_add
local notation "nfl"=>Nat.floor_le
local notation "nfi"=>Nat.le_floor_iff
local notation "nlc"=>Nat.le_ceil
local notation "dl"=>dite_eq_left
local notation "mf"=>mem_filter
local notation "mi"=>mem_Icc
local notation "mu0"=>mem_univ
local macro "np2":term=>`((Nat.pow_pos (by omega)))
local macro "bp":term=>`((by positivity))
local macro "bn":term=>`((by norm_num))
local macro "bo":term=>`((by omega))
local macro "bl":term=>`((by linarith))
local macro "po":tactic=>`(tactic|positivity)
local macro "nm":tactic=>`(tactic|norm_num)
local macro "nma":tactic=>`(tactic|norm_num [alpha])
local macro "om":tactic=>`(tactic|omega)
local macro "li":tactic=>`(tactic|linarith)
local macro "ll" "[" xs:term,* "]":tactic=>`(tactic|linarith [$xs,*])
local macro "mm" "[" xs:term,* "]":tactic=>`(tactic|nlinarith [$xs,*])
local macro "lu" "[" xs:term,* "]":tactic=>`(tactic|linarith only [$xs,*])
local macro "mu" "[" xs:term,* "]":tactic=>`(tactic|nlinarith only [$xs,*])
local macro "so" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic=>`(tactic|simp only [$xs,*] $(loc)?)
local macro "ds" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic=>`(tactic|dsimp only [$xs,*] $(loc)?)
local macro "si":tactic=>`(tactic|split_ifs)
local macro "rg":tactic=>`(tactic|ring)
local macro "pc":tactic=>`(tactic|push_cast)
local macro "mc" t:term : tactic=>`(tactic|exact_mod_cast $t)
local macro "J" t:term : tactic=>`(tactic|exact $t)
local macro "rf" t:term : tactic=>`(tactic|refine $t)
local macro "bc" h:ident ":" p:term : tactic=>`(tactic|by_cases $h:ident : $p)
local macro "l" h:ident ":" t:term ":=" v:term : tactic=>`(tactic|have $h:ident : $t := $v)
local macro "G" ":" t:term ":=" v:term : tactic=>`(tactic|have : $t := $v)
local macro "z" h:ident ":=" v:term : tactic=>`(tactic|have $h:ident := $v)
local macro "z" ":=" v:term : tactic=>`(tactic|have := $v)
private abbrev t2_b (y:V):=logWin y (y^ax)
private lemma t2_m {x a b:V} (h:1<=x) (e:a<=b):x^a<=x^b:=rpow_le_rpow_of_exponent_le h e
private lemma t2_f {x:V} (h:0<x) (a:V):0<x^a:=rpow_pos_of_pos h a
private lemma t2_j {x:V} (h:0<=x) (a:V):0<=x^a:=rpow_nonneg h a
private lemma t2_i {a b c:V} (h:a<=b) (hc:0<=c):c*a<=c*b:=mul_le_mul_of_nonneg_left h hc
private lemma t2_n {a b c:V} (h:a<=b) (hc:0<=c):a*c<=b*c:=mul_le_mul_of_nonneg_right h hc
private lemma t2_I {a b c:V} (ha:0<=a) (hc:0<c) (h:c<=b):a/b<=a/c:=div_le_div_of_nonneg_left ha hc h
private lemma t2_P {a b c:V} (h:a<=b) (hc:0<=c):a/c<=b/c:=div_le_div_of_nonneg_right h hc
private lemma t2_J {a b:U} (h:a<=b):(3:V)^a<=3^b:=pow_le_pow_right₀ bn h
private lemma t2_G (n:U):(0:V)<=n:=Nat.cast_nonneg n
private lemma t2_r {a b:U} (h:a<=b):(a:V)<=b:=Nat.cast_le.2 h
private lemma t2_Z {lo hi:V} (hhi:0<=hi) {N:U} (h:N∈logWin lo hi):lo<=N/\(N:V)<=hi/\N % 2=1:=by
 so[logWin,mf,mi] at h;J ⟨(nlc lo).trans (t2_r h.1.1),(t2_r h.1.2).trans (nfl hhi),h.2⟩
private lemma t2_K {s t:Fs U} (h:s⊆t):∑n∈s,(n:V)⁻¹<=∑n∈t,(n:V)⁻¹:=
 sum_le_sum_of_subset_of_nonneg h λ _ _ _=>by po
private lemma t2_t {α:Type*} {s:Fs α} {f:α->V} {c:V} (h:∀x∈s,f x<=c):∑x∈s,f x<=s.card*c:=by simpa[nsmul_eq_mul] using ss h
private lemma t2_ab (S:Fs U):0<=lw S:=sum_nonneg λ _ _=>by po
private lemma t2_ac (S:Fs U) (P:U->Prop):0<=lp S P:=
 div_nonneg (sum_nonneg λ _ _=>by po) (t2_ab S)
private lemma t2_L {S:Fs U} {P Q:U->Prop} (h:∀n∈S,P n->Q n):lp S P<=lp S Q:=
 t2_P (t2_K λ n hn=>by so[mf] at hn ⊢;J ⟨hn.1,h n hn.1 hn.2⟩) (t2_ab S)
private lemma t2_0 {S:Fs U} {P Q:U->Prop} (h:∀n∈S,P n↔Q n):lp S P=lp S Q:=by
 unfold logProb;congr 1;J sc (by ext n;so[mf];J and_congr_right (h n)) λ _ _=>rfl
private lemma t2_1 (S:Fs U) (P Q:U->Prop):lp S (λ n=>P n/\Q n)+lp S (λ n=>P n/\¬ Q n)=lp S P:=by
 unfold logProb;rw[<-add_div];congr 1;rw[<-sum_filter_add_sum_filter_not (S.filter P) Q]
 congr 1<;>J sc (by ext n;simp[and_assoc]) λ _ _=>rfl
private lemma t2_ad (S:Fs U) (P Q:U->Prop):lp S (λ n=>P n\/Q n)<=lp S P+lp S Q:=by
 z:=t2_1 S (λ n=>P n\/Q n) P;z:=t2_0 (S:=S) (P:=λ n=>(P n\/Q n)/\P n) (Q:=P) λ _ _=>⟨And.right,λ h=>⟨Or.inl h,h⟩⟩;z:=t2_L (S:=S) (P:=λ n=>(P n\/Q n)/\¬ P n) (Q:=Q) λ _ _ h=>h.1.resolve_left h.2;li
private lemma t2_ae {S:Fs U} {P Q R:U->Prop} (h:∀n∈S,R n->(P n↔Q n)):|lp S P-lp S Q|<=lp S (λ n=>¬ R n):=by
 z:=t2_1 S P R;z:=t2_1 S Q R
 z:=t2_0 (S:=S) (P:=λ n=>P n/\R n) (Q:=λ n=>Q n/\R n)
  λ n hn=>⟨λ⟨a,b⟩=>⟨(h n hn b).1 a,b⟩,λ⟨a,b⟩=>⟨(h n hn b).2 a,b⟩⟩
 z:=t2_L (S:=S) (P:=λ n=>P n/\¬ R n) (Q:=λ n=>¬ R n) λ _ _ h=>h.2;z:=t2_L (S:=S) (P:=λ n=>Q n/\¬ R n) (Q:=λ n=>¬ R n) λ _ _ h=>h.2;rw[abs_le];constructor<;>ll[t2_ac S (λ n=>P n/\¬ R n),t2_ac S (λ n=>Q n/\¬ R n)]
private lemma t2_af {t:V} (ht:0<t):1-t⁻¹<=log t:=by
 z h:=log_le_sub_one_of_pos (inv_pos.2 ht);rw[log_inv] at h;li
private lemma t2_aE {T:Fs U} {q:U} {M0 M1:V} (hq:0<q) (h0:0<M0) (h01:M0<=M1) (hb:∀M∈T,M0<=M/\(M:V)<=M1) (hm:∀a∈T,∀b∈T,a≡b [MOD q]):∑M∈T,(M:V)⁻¹<=M0⁻¹+(q:V)⁻¹*log (M1/M0):=by
 rcases T.eq_empty_or_nonempty with rfl | hT
 . rw[sum_empty];z:=log_nonneg ((one_le_div h0).2 h01);po
 set m:=T.min' hT;z c:=min'_mem T hT;z f:=(hb m c).1;l r:(0:V)<m:=h0.trans_le f;l d:(0:V)<q:=ncp hq;set K:=(⌊M1⌋₊ - m)/q;rw[<-add_sum_erase T (λ n=>(n:V)⁻¹) c]
 l i:T.erase m⊆(range K).image (λ k=>m+(k+1)*q):=λ M hM=>by
  rw[mem_erase] at hM;l s:m<=M:=min'_le T M hM.2;rcases (Nat.modEq_iff_dvd' s).1 (hm m c M hM.2) with ⟨t,ht⟩
  l j:1<=t:=by
   by_contra h
   l p:t=0:=by om
   rw[p,mul_zero] at ht;om
  z:=(nfi (h0.le.trans h01)).2 (hb M hM.2).2;G:t<=K:=(Nat.le_div_iff_mul_le hq).2 (by rw[mc2];om)
  rf mem_image.2 ⟨t-1,mem_range.2 bo,?_⟩
  G:(t-1+1)*q=q*t:=by rw[Nat.sub_add_cancel j,mc2]
  om
 l u:∑k∈range K,((m+(k+1)*q:U):V)⁻¹<=(q:V)⁻¹*log ((m+K*q)/m):=by
  rw[show log ((m+K*q)/m)=∑k∈range K,(log (m+((k+1:U):V)*q)-log (m+k*q)) by
   rw[sum_range_sub (λ k=>log (m+k*q)) K,Nat.cast_zero,zero_mul,add_zero,ld bp r.ne'],ms]
  rf ss λ k _=>?_
  set a:V:=(m:V)+k*q;l v:0<a:=by ds[a];po
  rw[show ((m+(k+1)*q:U):V)=a+q by so[a];pc;rg,
    show (m:V)+((k+1:U):V)*q=a+q by so[a];pc;rg,
    <-ld bl v.ne']
  z w:=t2_af (div_pos (by li:0<a+q) v);l x:1-((a+q)/a)⁻¹=q*(a+q)⁻¹:=by field_simp [v.ne',(by li:(0:V)<a+q).ne'];rg
  J (inv_mul_cancel_left₀ d.ne' _).symm.trans_le (t2_i (x ▸ w) (in2 d.le))
 l g:(m:V)+K*q<=M1:=
  (by mc (show m+K*q<=⌊M1⌋₊ by
   so[K];z:=Nat.div_mul_le_self (⌊M1⌋₊ - m) q
   z:=(nfi (h0.le.trans h01)).2 (hb m c).2;om):(m:V)+K*q<=⌊M1⌋₊).trans
   (nfl (h0.le.trans h01))
 l ht:∑M∈T.erase m,(M:V)⁻¹<=(q:V)⁻¹*log (M1/M0):=by
  calc _<=∑M∈(range K).image (λ k=>m+(k+1)*q),(M:V)⁻¹:=t2_K i
   _=∑k∈range K,((m+(k+1)*q:U):V)⁻¹:=sum_image λ a _ b _ e=>by
        z:=Nat.eq_of_mul_eq_mul_right hq (by om:(a+1)*q=(b+1)*q);om
   _<=(q:V)⁻¹*log ((m+K*q)/m):=u
   _<=(q:V)⁻¹*log (M1/M0):=t2_i (lg bp (dld bl g h0 f)) (in2 d.le)
 ll[ia h0 f]
private lemma t2_2 {q r1 r2 a b:U} (_:0<q) (h1:r1<q) (h2:r2<q) (ha:1<=a):∑n∈(Icc a b).filter (λ n=>n % q=r2),(n:V)⁻¹<=∑n∈(Icc a b).filter (λ n=>n % q=r1),(n:V)⁻¹+(a:V)⁻¹:=by
 set p:=(Icc a b).filter (λ n=>n % q=r1);set i:=(Icc a b).filter (λ n=>n % q=r2);set d:=if r1<=r2 then r2-r1 else q+r2-r1;G:d<q:=by so[d];si<;>om
 rw[<-sum_filter_add_sum_filter_not i (λ n=>n<a+d)];set f:=i.filter (λ n=>n<a+d);set c:=i.filter (λ n=>¬ n<a+d)
 G:∑n∈c,(n:V)⁻¹<=∑n∈p,(n:V)⁻¹:=by
  l j:c.image (· - d)⊆p:=λ m hm=>by
   rcases mem_image.1 hm with ⟨n,g,rfl⟩;so[c,i,p,mf,mi] at g ⊢
   rf ⟨⟨by om,by om⟩,?_⟩
   z h:=Nat.div_add_mod n q;rw[g.1.2] at h
   bc hr: r1<=r2
   . l hd:d=r2-r1:=by simp[d,hr]
     l heq:n-d=r1+(n/q)*q:=by rw[hd];rw[mc2] at h;om
     rw[heq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h1]
   . l hd:d=q+r2-r1:=by simp[d,hr]
     rcases Nat.eq_zero_or_pos (n/q) with hq0 | hq1
     . rw[hq0,mul_zero,zero_add] at h;rw[hd] at g;om
     G:q*(n/q)=(n/q-1)*q+q:=by
      conv_lhs=>rw[show n/q=(n/q-1)+1 by om]
      rg
     l heq:n-d=r1+(n/q-1)*q:=by rw[hd];om
     rw[heq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h1]
  calc _<=∑n∈c,(((n-d:U):V))⁻¹:=ss λ n g=>by
        so[c,i,mf,mi] at g;J ia (by mc (by om:0<n-d)) (t2_r (Nat.sub_le n d))
   _=∑m∈c.image (· - d),(m:V)⁻¹:=by
        symm;rf sum_image λ u hu v hv e=>?_
        ds[c] at hu hv;G:¬ u<a+d:=(k1 (mem_coe.1 hu)).2;G:¬ v<a+d:=(k1 (mem_coe.1 hv)).2;om
   _<=_:=t2_K j
 G:∑n∈f,(n:V)⁻¹<=(a:V)⁻¹:=by
  l s:f.card<=1:=card_le_one.2 λ u hu v hv=>by
   so[f,i,mf,mi] at hu hv;z r:=Nat.div_add_mod u q;rw[hu.1.2] at r;z t:=Nat.div_add_mod v q;rw[hv.1.2] at t
   l k:u/q=v/q:=by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    . have:=Nat.mul_le_mul_left q (show u/q+1<=v/q by om);rw[mul_add,mul_one] at this;om
    . have:=Nat.mul_le_mul_left q (show v/q+1<=u/q by om);rw[mul_add,mul_one] at this;om
   rw[k] at r;om
  l h1:∑n∈f,(n:V)⁻¹<=(f.card:V)*(a:V)⁻¹:=
   t2_t λ n g=>by so[f,i,mf,mi] at g;J ia (ncp ha) (t2_r g.1.1.1)
  G:(f.card:V)<=1:=by mc s
  mm[show (0:V)<=(a:V)⁻¹ by po]
 li
private lemma t2_3 {lo hi:V} (h1:1<=lo) (hle:lo<=hi):|lw (logWin lo hi)-(1/2)*log (hi/lo)|<=1:=by
 unfold logWeight logWin;l e:0<lo:=zero_lt_one.trans_le h1;l d:0<hi:=e.trans_le hle;set a:=⌈lo⌉₊;set b:=⌊hi⌋₊;l c:1<=a:=Nat.lt_ceil.2 (by simpa using e)
 G:a-1<=b:=Nat.le_of_lt_succ (by
  mc (show ((a-1:U):V)<(b+1:U) by
   pc;ll[Nat.lt_ceil.1 (show a-1<a by om),Nat.lt_floor_add_one hi]))
 l g:Icc 1 (a-1) ∪ Icc a b=Icc 1 b:=by ext n;so[mem_union,mi];om
 l f:∀k:U,(harmonic k:V)=∑n∈Icc 1 k,(n:V)⁻¹:=
  λ k=>by so[harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
 G:(harmonic (a-1):V)+∑n∈Icc a b,(n:V)⁻¹=(harmonic b:V):=by
  rw[f,f,<-g,sum_union (disjoint_left.2 λ n h1 h2=>by so[mi] at h1 h2;om)]
 z:=log_le_harmonic_floor hi d.le;z:=harmonic_floor_le_one_add_log hi (h1.trans hle)
 G:log lo<=(harmonic (a-1):V):=
  (lg e (nlc lo)).trans (by simpa[Nat.sub_add_cancel c] using log_add_one_le_harmonic (a-1))
 G:(harmonic (a-1):V)<=1+log lo:=by
  G:log ((a-1:U):V)<=log lo:=by
   bc h: a=1
   . simp[h,log_nonneg h1]
   . J lg (by mc (by om:0<a-1)) (Nat.lt_ceil.1 bo).le
  ll[harmonic_le_one_add_log (a-1)]
 G:∑n∈(Icc a b).filter (λ n=>n % 2=1),(n:V)⁻¹+
   ∑n∈(Icc a b).filter (λ n=>n % 2=0),(n:V)⁻¹=∑n∈Icc a b,(n:V)⁻¹:=by
  rw[show (Icc a b).filter (λ n=>n % 2=0)=(Icc a b).filter (λ n=>¬ n % 2=1) by
   ext n;so[mf];J and_congr_right λ _=>by om,sum_filter_add_sum_filter_not]
 z:=t2_2 (q:=2) (r1:=0) (r2:=1) (b:=b) bo bo bo c;z:=t2_2 (q:=2) (r1:=1) (r2:=0) (b:=b) bo bo bo c;G:(a:V)⁻¹<=1:=(inv_le_one₀ (ncp c)).2 (by mc c);rw[ld d.ne' e.ne',abs_le];constructor<;>li
private lemma t2_y (a:U):0<=wG2 a:=by unfold wG2;si<;>po
private lemma t2_ag:Summable wG2:=
 (summable_geometric_of_abs_lt_one (by nm:|(2:V)⁻¹| < 1)).of_nonneg_of_le t2_y λ a=>by
  unfold wG2;si
  . po
  . J le_rfl
private lemma t2_aF {n:U} {f:(Fin n->U)->V} {B:V} (hB:∀a,|f a|<=B):|H n f|<=B:=by
 l d:0<=H n (λ a=>B+(-1)*f a):=E_geom2_nonneg λ a=>by ll[(al1 (hB a)).2]
 l c:0<=H n (λ a=>B+f a):=E_geom2_nonneg λ a=>by ll[(al1 (hB a)).1]
 l b:∃C,∀_:Fin n->U,|B|<=C:=⟨|B|,λ _=>le_rfl⟩;rw[E_geom2_add b ⟨B,λ a=>by simpa using hB a⟩,E_geom2_const,E_geom2_smul] at d;rw[E_geom2_add b ⟨B,hB⟩,E_geom2_const] at c;rw[abs_le];constructor<;>li
private lemma t2_aG (n:U):∀(S:Fs (Fin n->U)) (f:(Fin n->U)->V),H n (λ a=>if a∈S then f a else 0)=∑a∈S,(∏i,wG2 (a i))*f a:=by
 induction n with
 | zero=>
   intro S f
   bc h: Fin.elim0∈S
   . rw[show S={Fin.elim0} by ext a;simp[Subsingleton.elim a Fin.elim0,h]];simp[E_geom2]
   . rw[show S=∅ by ext a;simp[Subsingleton.elim a Fin.elim0,h]];simp[E_geom2]
 | succ n ih=>
   intro S f;so[E_geom2];let m:=S.image (λ a=>a 0);let c:U->Fs (Fin n->U):=λ a0=>(S.filter (λ a=>a 0=a0)).image Fin.tail
   l b:∀a0 v,fc a0 v∈S↔v∈c a0:=λ a0 v=>by
    so[c,mem_image,mf]
    J ⟨λ h=>⟨fc a0 v,⟨h,Fin.cons_zero _ _⟩,Fin.tail_cons _ _⟩,
     λ⟨a,⟨ha,k⟩,ht⟩=>by rw[<-k,<-ht,Fin.cons_self_tail];J ha⟩
   simp_rw[b,ih]
   rw[tsum_eq_sum (s:=m) λ a0 ha0=>by
    l p:c a0=∅:=by
     ext v;so[notMem_empty,iff_false,<- b]
     J λ hv=>ha0 (mem_image.2 ⟨fc a0 v,hv,Fin.cons_zero _ _⟩)
    simp[p]]
   rw[<-sum_fiberwise_of_maps_to (t:=m) (g:=λ a:Fin (n+1)->U=>a 0) (λ a ha=>mem_image_of_mem _ ha)]
   rf sc rfl λ a0 _=>?_
   rw[ms];ds[c]
   rf (sum_image λ a1 h1 a2 h2 e=>by
    z j:=(k1 (mem_coe.1 h1)).2;z d:=(k1 (mem_coe.1 h2)).2
    rw[<-Fin.cons_self_tail a1,<-Fin.cons_self_tail a2,j,d,e]).trans ?_
   rf sc rfl λ a ha=>?_
   z k:=(k1 ha).2;rw[Fin.prod_univ_succ,<-k,Fin.cons_self_tail,ma];rfl
private lemma t2_aH (n:U):∀(f:(Fin (n+1)->U)->V),(∃B,∀a,|f a|<=B)->H (n+1) f=∑' b:U,wG2 b*H n (λ u=>f (Fin.snoc u b)):=by
 induction n with
 | zero=>
   intro f _;so[E_geom2]
   rf tsum_congr λ a=>ca (wG2 a*f ·) ?_
   ext i;l c:i=0:=Fin.ext (by simp)
   subst c;simp[Fin.snoc_zero]
 | succ n ih=>
   intro f ⟨B,hB⟩;let F a b:=wG2 a*(wG2 b*H n (λ u=>f (fc a (Fin.snoc u b))))
   l d:Summable (Function.uncurry F):=
    .of_norm_bounded ((t2_ag.mul_of_nonneg t2_ag t2_y t2_y).mul_right B) λ⟨a,b⟩=>by
     ds[Function.uncurry,F];rw[Real.norm_eq_abs,abs_mul,abs_mul,aon (t2_y a),aon (t2_y b),ma (wG2 a)];J t2_i (t2_i (t2_aF λ u=>hB _) (t2_y b)) (t2_y a)
   calc _=∑' a,wG2 a*H (n+1) (λ v=>f (fc a v)):=rfl
    _=∑' a,∑' b,F a b:=tsum_congr λ a=>by rw[ih (λ v=>f (fc a v)) ⟨B,λ _=>hB _⟩,tsum_mul_left]
    _=∑' b,∑' a,F a b:=d.tsum_comm.symm
    _=∑' b,wG2 b*H (n+1) (λ w=>f (Fin.snoc w b)):=tsum_congr λ b=>by
         so[E_geom2];rw[<-tsum_mul_left];J tsum_congr λ a=>by ds[F];simp_rw[Fin.cons_snoc_eq_snoc_cons];rw[mlc]
private lemma t2_aI (n:U):∀(f:(Fin n->U)->V),(∃B,∀a,|f a|<=B)->H n (λ a=>f (λ i=>a (Fin.rev i)))=H n f:=by
 induction n with
 | zero=>intro f _;so[E_geom2];J ca f (Subsingleton.elim _ _)
 | succ n ih=>
   intro f ⟨B,hB⟩;rw[t2_aH n f ⟨B,hB⟩];so[E_geom2]
   rf tsum_congr λ a0=>ca (wG2 a0*·) ?_
   J (ca (H n) (funext λ v=>ca f (Fin.cons_comp_rev a0 v))).trans
    (ih (λ u=>f (Fin.snoc u a0)) ⟨B,λ _=>hB _⟩)
private lemma t2_Q:∀{m n:U} (h:m<=n) (f:(Fin m->U)->V),H n (λ a=>f (λ i:Fin m=>a ⟨i.1,ll2 i.2 h⟩))=H m f
 | 0,n,_,f=>by
   so[show ∀a:Fin n->ℕ,(λ i:Fin 0=>a ⟨i.1,ll2 i.2 (Nat.zero_le n)⟩)=Fin.elim0 from
    λ _=>Subsingleton.elim _ _,E_geom2,E_geom2_const]
 | m+1,n,h,f=>by
   obtain ⟨n',rfl⟩:∃n',n=n'+1:=⟨n-1,by om⟩
   rf tsum_congr λ a0=>ca _ ?_
   l h':m<=n':=Nat.le_of_succ_le_succ h
   rf (ca (H n') (funext λ v=>ca f ?_)).trans (t2_Q h' λ u=>f (fc a0 u))
   ext i;cases i using Fin.cases with
   | zero=>rw[show (⟨(0:Fin (m+1)).1,ll2 (0:Fin (m+1)).2 h⟩:Fin (n'+1))=0 from Fin.ext (by simp)];simp
   | succ j=>rw[show (⟨j.succ.1,ll2 j.succ.2 h⟩:Fin (n'+1))=(⟨j.1,ll2 j.2 h'⟩:Fin n').succ from Fin.ext (by simp)];so[Fin.cons_succ]
private lemma t2_ah:∀(n:U) {f g:(Fin n->U)->V},(∀a,(∀i,1<=a i)->f a=g a)->H n f=H n g
 | 0,_,_,h=>h Fin.elim0 λ i=>i.elim0
 | n+1,f,g,h=>tsum_congr λ a0=>by
   bc ha0: a0=0
   . simp[ha0,wG2]
   . J ca _ (t2_ah n λ v hv=>h (fc a0 v) λ i=>Fin.cases (by simp;om) (λ j=>hv j) i)
private lemma t2_4 {ι:Type*} [DecidableEq ι] (n:U) (s:Fs ι) (f:ι->(Fin n->U)->V) (B:V) (hf:∀i∈s,∀a,|f i a|<=B):H n (λ a=>∑i∈s,f i a)=∑i∈s,H n (f i):=by
 induction s using Finset.induction_on with
 | empty=>simp[E_geom2_const]
 | insert x t hx ih=>
   l b:∀i∈t,∀a,|f i a|<=B:=λ i hi=>hf i (mem_insert_of_mem hi);simp_rw[sum_insert hx]
   rw[E_geom2_add ⟨B,hf x (mem_insert_self x t)⟩
    ⟨t.card*B,λ a=>(ass _ _).trans (t2_t λ i hi=>b i hi a)⟩,ih b]
private lemma t2_ai (N:U):sy N*2^v2 (3*N+1)=3*N+1:=Nat.div_mul_cancel (Nat.ordProj_dvd _ 2)
private lemma t2_z {N:U} (hN:N % 2=1):∀n:U,(sy^[n] N) % 2=1
 | 0=>hN
 | n+1=>by
   rw[isa];l h:¬ 2∣sy (sy^[n] N):=Nat.not_dvd_ordCompl Nat.prime_two bo;om
private lemma t2_aj {N:U} (hN:N % 2=1) (j:U):(0:V)<sy^[j] N:=by
 mc (show 0<sy^[j] N by z:=t2_z hN j;om)
private lemma t2_ak {N:U} (hN:N % 2=1) (n:U) (i:Fin n):1<=vv n N i:=
 (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two bo).1 (by z:=t2_z hN i.1;om)
private lemma t2_u {n:U} (a:Fin n->U):ps a n=∑i,a i:=sc rfl λ i _=>by simp[i.2]
private lemma t2_R {n:U} (a:Fin (n+1)->U):ps a (n+1)=ps (λ i:Fin n=>a i.castSucc) n+a (fl n):=by
 rw[t2_u,Fin.sum_univ_castSucc,<-t2_u]
private lemma t2_aJ {n:U} (a:Fin n->U) {i:U} (_:i<=n):ps a i+ssum a i n=ps a n:=by
 unfold psum ssum;rw[<-sum_add_distrib]
 rf sc rfl λ t _=>?_
 bc h: t.1 < i<;>simp[h,show i<=t.1↔¬ t.1 < i by om,t.2]
private lemma t2_A {m n:U} (h:m<=n) (a:Fin n->U) {k:U} (hk:k<=m):ps (λ i:Fin m=>a ⟨i.1,ll2 i.2 h⟩) k=ps a k:=by
 unfold psum
 calc _=∑j∈(univ:Fs (Fin n)).filter (λ j=>j.1<m),if j.1<k then a j else 0:=
       sum_bij (λ i _=>⟨i.1,ll2 i.2 h⟩) (λ i _=>by simp[i.2])
        (λ _ _ _ _ e=>Fin.ext (Fin.mk.inj e))
        (λ j hj=>⟨⟨j.1,(k1 hj).2⟩,mu0 _,rfl⟩) (λ _ _=>rfl)
  _=_:=sum_subset (subset_univ _) λ j _ hj=>by
       G:¬ j.1<m:=by simpa using hj
       simp[show ¬ j.1<k by om]
private lemma t2_aK {n:U} {a:Fin n->U} (ha:∀i,1<=a i):∏i,wG2 (a i)=((2:V)^ps a n)⁻¹:=by
 l b:∀i,wG2 (a i)=((2:V)^a i)⁻¹:=λ i=>by
  unfold wG2;simp[show a i≠0 by z:=ha i;om,inv_pow]
 simp_rw[b,prod_inv_distrib,prod_pow_eq_pow_sum,t2_u]
private def t2_d (n:U) (a:Fin n->U):U:=∑m:Fin n,3^(n-1-m.1)*2^ps a m.1
private abbrev t2_e (n:U) (a:Fin n->U):V:=(t2_d n a:V)/2^ps a n
private lemma t2_5 (n:U) (a:Fin (n+1)->U):t2_d (n+1) a=3*t2_d n (λ i=>a i.castSucc)+2^ps (λ i:Fin n=>a i.castSucc) n:=by
 unfold t2_d;rw[Fin.sum_univ_castSucc,ms];congr 1
 . rf sc rfl λ m _=>?_
   so[Fin.val_castSucc];rw[show n+1-1-m.1=(n-1-m.1)+1 by z:=m.2;om,pow_succ',ma]
   congr 2;J ca (2^·) (t2_A (Nat.le_succ n) a (le_of_lt m.2)).symm
 . so[Fin.val_last,Nat.add_sub_cancel,Nat.sub_self,pow_zero,one_mul,<- t2_A (Nat.le_succ n) a le_rfl];rfl
private lemma t2_M:∀n N:U,3^n*N+t2_d n (vv n N)=2^ps (vv n N) n*sy^[n] N
 | 0,_=>by simp[t2_d,psum]
 | n+1,N=>by
   rw[isa,t2_5,t2_R,pow_succ' 3 n,pa 2]
   show 3*3^n*N+(3*t2_d n (vv n N)+2^ps (vv n N) n)=
    2^ps (vv n N) n*2^v2 (3*sy^[n] N+1)*sy (sy^[n] N)
   calc _=3*(3^n*N+t2_d n (vv n N))+2^ps (vv n N) n:=by rg
    _=2^ps (vv n N) n*(3*sy^[n] N+1):=by rw[t2_M n N];rg
    _=_:=(ca (2^ps (vv n N) n*·) (t2_ai (sy^[n] N)).symm).trans (by rg)
private lemma t2_S (n N:U):(sy^[n] N:V)=3^n*((2:V)^ps (vv n N) n)⁻¹*N+t2_e n (vv n N):=by
 l h:(3:V)^n*N+t2_d n (vv n N)=2^ps (vv n N) n*sy^[n] N:=by mc t2_M n N
 l a:(2:V)^ps (vv n N) n≠0:=by po
 unfold t2_e;field_simp [a];li
private lemma t2_al:∀(n:U) (a:Fin n->U),2*t2_d n a<=(3^n-1)*2^ps a n
 | 0,_=>by simp[t2_d]
 | n+1,a=>by
   let a':=λ i:Fin n=>a i.castSucc;rw[t2_5,t2_R,pa 2]
   calc _=3*(2*t2_d n a')+2*2^ps a' n:=by rg
    _<=3*((3^n-1)*2^ps a' n)+2*2^ps a' n:=Nat.add_le_add_right (Nat.mul_le_mul_left 3 (t2_al n a')) _
    _=(3^(n+1)-1)*2^ps a' n:=by
         rw[<-ma,<-add_mul,show 3*(3^n-1)+2=3^(n+1)-1 by
          rw[pow_succ'];z:=Nat.one_le_pow n 3 bo;om]
    _<=_:=Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ np2)
private lemma t2_T (n:U) (a:Fin n->U):t2_e n a<=3^n:=by
 l h:(2*t2_d n a:V)<=(3:V)^n*2^ps a n:=by
  mc (t2_al n a).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
 rw[dli bp];ll[show (0:V)<=t2_d n a by po]
private lemma t2_am:∀{n N M:U} {a:Fin n->U},M % 2=1->(∀i,1<=a i)->3^n*N+t2_d n a=2^ps a n*M->sy^[n] N=M/\vv n N=a
 | 0,_,_,_,_,_,h=>by simp[t2_d,psum] at h;J ⟨h,Subsingleton.elim _ _⟩
 | n+1,N,M,a,hM,ha,h=>by
   let a':=λ i:Fin n=>a i.castSucc;set an:=a (fl n);set s':=ps a' n;l han:1<=an:=ha (fl n);rw[t2_5,t2_R,pow_succ' 3 n,pa 2] at h
   l hnat:3*(3^n*N+t2_d n a')+2^s'=2^s'*(M*2^an):=by
    calc _=3*3^n*N+(3*t2_d n a'+2^s'):=by rg
     _=2^s'*2^an*M:=h
     _=_:=by rg
   l b:2^s'∣3^n*N+t2_d n a':=
    ((by nm:Nat.Coprime 2 3).pow_left _).dvd_of_dvd_mul_left (Nat.dvd_add_self_right.1 ⟨M*2^an,hnat⟩)
   set c:=(3^n*N+t2_d n a')/2^s'
   l g:3*c+1=M*2^an:=Nat.eq_of_mul_eq_mul_right (np2:0<2^s') <| by
    rw[show (3*c+1)*2^s'=3*(c*2^s')+2^s' by rg,Nat.div_mul_cancel b,hnat,mc2]
   l f:c % 2=1:=by
    G:2∣M*2^an:=dvd_mul_of_dvd_right (dvd_pow_self 2 bo) M;om
   obtain ⟨e,j⟩:=t2_am (N:=N) f (λ i=>ha i.castSucc) ((Nat.div_mul_cancel b).symm.trans (mc2 c (2^s')))
   l d:v2 (3*c+1)=an:=by
    rw[g];unfold v2
    rw[Nat.factorization_mul bo (np2).ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd bo,Nat.factorization_pow_self Nat.prime_two,zero_add]
   l k:sy c=M:=by unfold syr;rw[d,g,Nat.mul_div_cancel _ np2]
   rf ⟨by rw[isa,e,k],?_⟩
   ext i
   bc hi: i.1<n
   . rw[show i=(⟨i.1,hi⟩:Fin n).castSucc from Fin.ext rfl]
     show vv n N ⟨i.1,hi⟩=a' ⟨i.1,hi⟩;rw[j]
   . rw[show i=fl n from Fin.ext (by so[Fin.val_last];z:=i.2;om)]
     show v2 (3*sy^[n] N+1)=an;rw[e,d]
private lemma t2_U (k:U):(2:zm (3^k))*(2:zm (3^k))⁻¹=1:=
 ZMod.coe_mul_inv_eq_one 2 ((by nm:Nat.Coprime 2 3).pow_right k)
private lemma t2_an (n:U) (a:Fin n->U):((t2_d n a:U):zm (3^n))=2^ps a n*oz n n a:=by
 unfold t2_d offsetZMod;rw[Nat.cast_sum,ms]
 rf sc rfl λ m _=>?_
 rw[<-t2_aJ a (le_of_lt m.2),pa];pc
 l b:(2:zm (3^n))^ssum a m.1 n*((2:zm (3^n))⁻¹)^ssum a m.1 n=1:=by
  rw[<-mul_pow,t2_U,one_pow]
 rw[<-mul_one ((3:zm (3^n))^(n-1-m.1)*2^ps a m.1),<-b];rg
private lemma t2_ao {n N M:U} {a:Fin n->U} (h:3^n*N+t2_d n a=2^ps a n*M):(M:zm (3^n))=oz n n a/\N=(2^ps a n*M-t2_d n a)/3^n/\(N:V)=(2:V)^ps a n*(M-t2_e n a)/3^n:=by
 l j:(M:zm (3^n))=oz n n a:=by
  z e:=ca (Nat.cast (R:=zm (3^n))) h;l g:((3^n:U):zm (3^n))=0:=(ZMod.natCast_eq_zero_iff _ _).2 dvd_rfl
  push_cast at e g;rw[g,zero_mul,zero_add,t2_an] at e
  z i:=ca (((2:zm (3^n))⁻¹)^ps a n*·) e;l f:((2:zm (3^n))⁻¹)^ps a n*2^ps a n=1:=by rw[<-mul_pow,mc2,t2_U,one_pow]
  rw[<-ma,f,one_mul,<-ma,f,one_mul] at i;J i.symm
 l d:(N:V)=(2:V)^ps a n*(M-t2_e n a)/3^n:=by
  G:(3:V)^n*N+t2_d n a=2^ps a n*M:=by mc h
  l b:(3:V)^n≠0:=by po
  l c:(2:V)^ps a n≠0:=by po
  unfold t2_e;field_simp [b,c];li
 J ⟨j,by rw[show 2^ps a n*M-t2_d n a=3^n*N by om,Nat.mul_div_cancel_left N np2],d⟩
private lemma t2_aL {n M:U} {a:Fin n->U} (hz:(M:zm (3^n))=oz n n a) (hle:t2_e n a<=M):3^n*((2^ps a n*M-t2_d n a)/3^n)+t2_d n a=2^ps a n*M:=by
 l b:t2_d n a<=2^ps a n*M:=by
  rw[dli bp] at hle;mc (by li:(t2_d n a:V)<=2^ps a n*M)
 l c:t2_d n a≡2^ps a n*M [MOD 3^n]:=by
  rw[<-ZMod.natCast_eq_natCast_iff,t2_an,<-hz];pc;rfl
 rw[Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' b).1 c),Nat.sub_add_cancel b]
private lemma t2_aM {m M1 M2:U} (h1:M1 % 2=1) (h2:M2 % 2=1) (h:vv m M1=vv m M2):M1≡M2 [MOD 2^(ps (vv m M1) m+1)]:=by
 set a:=vv m M1;z f:=t2_M m M1;l e:3^m*M2+t2_d m a=2^ps a m*sy^[m] M2:=by have:=t2_M m M2;rwa[<-h] at this
 l c:∀O,O % 2=1->2^ps a m*O≡2^ps a m [MOD 2^(ps a m+1)]:=λ O hO=>by
  l d:2^ps a m*O=2^ps a m+2^(ps a m+1)*(O/2):=by
   l b:O=2*(O/2)+1:=by om
   J (ca (2^ps a m*·) b).trans (by rw[pow_succ];rg)
  show (2^ps a m*O) % _=2^ps a m % _;rw[d,Nat.add_mul_mod_self_left]
 J (((f ▸ c _ (t2_z h1 m)).trans (e ▸ c _ (t2_z h2 m)).symm).add_right_cancel'
  (t2_d m a)).cancel_left_of_coprime (((by nm:Nat.Coprime 2 3).pow_left _).pow_right _)
private lemma t2_aN (n k:U) (a:Fin n->U):oz n k (λ i=>a (Fin.rev i))=rv n k a:=by
 unfold offsetZMod offsetRevZMod
 rf Fintype.sum_equiv Fin.revPerm _ _ λ m=>?_
 rw[show n-1-m.1=(Fin.revPerm m).1 by simp[Fin.revPerm,Fin.val_rev];om]
 congr 2;unfold ssum psum
 rf Fintype.sum_equiv Fin.revPerm _ _ λ t=>?_
 change (if m.1<=t.1/\t.1<n then a t.rev else 0)=if t.rev.1<m.rev.1+1 then a t.rev else 0;J if_congr (by rw[Fin.val_rev,Fin.val_rev];z:=m.2;z:=t.2;constructor<;>om) rfl rfl
private lemma t2_aO {m n:U} (h:m<=n) (X:zm (3^m)):∑Y'∈univ.filter (λ Y':zm (3^n)=>ZMod.castHom (pow_dvd_pow 3 h) (zm (3^m)) Y'=X),sp n Y'=sp m X:=by
 let φ:=ZMod.castHom (pow_dvd_pow 3 h) (zm (3^m));l j:φ (2:zm (3^n))=2:=by simpa using map_natCast φ 2
 l f:φ (3:zm (3^n))=3:=by simpa using map_natCast φ 3
 l b:φ ((2:zm (3^n))⁻¹)=(2:zm (3^m))⁻¹:=by
  l k:(2:zm (3^m))*φ ((2:zm (3^n))⁻¹)=1:=by rw[<-j,<-map_mul,t2_U,map_one]
  rw[<-one_mul (φ _),<-t2_U m,mc2 (2:zm (3^m)),ma,k,mul_one]
 l d:∀a:Fin n->U,φ (rv n n a)=rv m m (λ i=>a ⟨i.1,ll2 i.2 h⟩):=λ a=>by
  unfold offsetRevZMod;rw[map_sum];simp_rw[map_mul,map_pow,f,b];symm;let g:Fin n->zm (3^m):=λ r=>(3:zm (3^m))^r.1*((2:zm (3^m))⁻¹)^ps a (r.1+1)
  calc _=∑r∈(univ:Fs (Fin n)).filter (λ r=>r.1<m),g r:=
        sum_bij (λ r _=>⟨r.1,ll2 r.2 h⟩) (λ r _=>by simp[r.2])
         (λ _ _ _ _ e=>Fin.ext (Fin.mk.inj e))
         (λ r hr=>⟨⟨r.1,(k1 hr).2⟩,mu0 _,rfl⟩)
         (λ r _=>by ds[g];rw[t2_A h a (Nat.succ_le_of_lt r.2)])
   _=_:=sum_subset (subset_univ _) λ r _ hr=>by
        G:¬ r.1<m:=by simpa using hr
        ds[g]
        rw[show (3:zm (3^m))^r.1=0 by
         simpa using (ZMod.natCast_eq_zero_iff (3^r.1) (3^m)).2 (pow_dvd_pow 3 bo),zero_mul]
 unfold syracProb;rw[<-t2_4 n _ _ 1 λ _ _ _=>by si<;>nm]
 l c:∀a:Fin n->U,
   (∑Y'∈univ.filter (λ Y':zm (3^n)=>φ Y'=X),if rv n n a=Y' then (1:V) else 0)=
   if rv m m (λ i=>a ⟨i.1,ll2 i.2 h⟩)=X then 1 else 0:=λ a=>by
  rw[sum_ite_eq];so[mf,mu0,true_and,d a]
 rf (ca (H n) (funext c)).trans (t2_Q h (λ a=>if rv m m a=X then 1 else 0))
private lemma t2_ap (k:U):Icc 1 (k+1)=insert (k+1) (Icc 1 k):=by ext v;so[mi,mem_insert];om
private lemma t2_6 {r:V} (h0:0<=r) (h1:r<1) (K:U):∑v∈Icc 1 K,r^v<=r/(1-r):=by
 G:(1-r)*∑v∈Icc 1 K,r^v=r-r^(K+1):=by
  induction K with | zero=>simp | succ k ih=>rw[t2_ap,sum_insert (by simp),mul_add,ih,pow_succ];rg
 rw[ldi bl,mc2];ll[pow_nonneg h0 (K+1)]
private lemma t2_aP (K:U):∑v∈Icc 1 K,(v:V)*((2:V)^v)⁻¹<=2:=by
 suffices ∑v∈Icc 1 K,(v:V)*((2:V)^v)⁻¹=2-(K+2)*((2:V)^K)⁻¹ by
  ll[show (0:V)<=(K+2)*((2:V)^K)⁻¹ by po]
 induction K with | zero=>simp | succ k ih=>rw[t2_ap,sum_insert (by simp),ih,pow_succ];pc;field_simp;rg
private lemma t2_7 {m:U} (A:Fs (Fin m->U)) (hA:∀a∈A,∀i,1<=a i) (g:Fin m->U->V) (c:Fin m->V) (h0:∀i v,0<=g i v) (hs:∀i K,∑v∈Icc 1 K,g i v<=c i):∑a∈A,∏i,g i (a i)<=∏i,c i:=by
 set K:=A.sup (λ a=>ps a m)
 l b:A⊆Fintype.piFinset (λ _:Fin m=>Icc 1 K):=λ a ha=>
  Fintype.mem_piFinset.2 λ i=>mem_Icc.2 ⟨hA a ha i,
   (by rw[t2_u];J single_le_sum (λ _ _=>Nat.zero_le _) (mu0 i):a i<=ps a m).trans
    (le_sup (f:=λ a=>ps a m) ha)⟩
 calc _<=∑a∈Fintype.piFinset (λ _:Fin m=>Icc 1 K),∏i,g i (a i):=
       sum_le_sum_of_subset_of_nonneg b λ _ _ _=>prod_nonneg λ _ _=>h0 _ _
  _=∏i,∑v∈Icc 1 K,g i v:=sum_prod_piFinset (Icc 1 K) g
  _<=_:=prod_le_prod₀ (λ _ _=>sum_nonneg λ _ _=>h0 _ _) λ i _=>hs i K
private lemma t2_aq {m:U} (A:Fs (Fin m->U)) (hA:∀a∈A,∀i,1<=a i):∑a∈A,((2:V)^ps a m)⁻¹<=1:=by
 simp_rw[t2_u,<-prod_pow_eq_pow_sum,<-prod_inv_distrib]
 simpa using t2_7 A hA (λ _ v=>((2:V)^v)⁻¹) (λ _=>1) (λ _ _=>by po)
  λ _ K=>by simp_rw[<-inv_pow];J (t2_6 bn bn K).trans bn
private lemma t2_aQ {m:U} (A:Fs (Fin (m+1)->U)) (hA:∀a∈A,∀i,1<=a i):∑a∈A,((2:V)^ps a (m+1))⁻¹*(a (fl m):V)<=2:=by
 let b:=fl m;let g:Fin (m+1)->U->V:=λ i v=>if i=b then (v:V)*((2:V)^v)⁻¹ else ((2:V)^v)⁻¹;let c:Fin (m+1)->V:=λ i=>if i=b then 2 else 1
 l d:∀a:Fin (m+1)->U,((2:V)^ps a (m+1))⁻¹*(a b:V)=∏i,g i (a i):=λ a=>by
  rw[<-mul_prod_erase univ (λ i=>g i (a i)) (mu0 b)]
  rw[show (∏i∈univ.erase b,g i (a i))=∏i∈univ.erase b,((2:V)^a i)⁻¹ from
   prod_congr rfl λ i hi=>by simp[g,(mem_erase.1 hi).1]]
  rw[t2_u,<-prod_pow_eq_pow_sum,<-prod_inv_distrib,<-mul_prod_erase univ (λ i=>((2:V)^a i)⁻¹) (mu0 b)];so[g,↓reduceIte];rg
 rf (sc rfl λ a _=>d a).trans_le ?_
 rf (t2_7 A hA g c (λ _ _=>by so[g];si<;>po) λ i K=>by
  so[g,c]
  si
  . J t2_aP K
  . simp_rw[<-inv_pow];J (t2_6 bn bn K).trans bn).trans_eq ?_
 rw[<-mul_prod_erase univ c (mu0 b)];so[c,↓reduceIte];rw[prod_eq_one λ i hi=>by simp[(mem_erase.1 hi).1],mul_one]
private lemma t2_aR {x M_lo:V} {n m0:U} {E':Fs U} (hx:1<x) (hm0:1<=m0) (hmn:m0<=n) (hMlo:0<M_lo) (hE':∀M∈E',M % 2=1/\HasPass x M/\pt x M=m0/\M_lo<=M) (h3m:(3:V)^(m0-1)<=x/2) (hc1:x^(1/2:V)*3^(n-m0)<=M_lo) (hc2:8*(3:V)^(n+m0)<=x^(1/4:V)) (X:zm (3^(n-m0))):(3:V)^(n-m0)*∑M∈E'.filter (λ M:U=>(M:zm (3^(n-m0)))=X),(M:V)⁻¹<=4:=by
 obtain ⟨b,rfl⟩:∃b,m0=b+1:=⟨m0-1,by om⟩;so[Nat.add_sub_cancel] at h3m;l d:0<x:=zero_lt_one.trans hx;let k:=n-(b+1);set f:V:=3^k;G:0<f:=by ds[f];po
 set SX:=E'.filter (λ M:U=>(M:zm (3^k))=X);set A:=SX.image (vv (b+1))
 l y:∀a∈A,∀i,1<=a i:=λ a ha i=>by
  rcases mem_image.1 ha with ⟨M,hM,rfl⟩;J t2_ak (hE' M (k1 hM).1).1 _ i
 change f*∑M∈SX,(M:V)⁻¹<=4;rw[<-sum_fiberwise_of_maps_to (g:=vv (b+1)) (λ M hM=>mem_image_of_mem _ hM),ms]
 have:log 2<=2*log (3/2):=by
  have:=lg bn (by nm:(2:V)<=(3/2)^(2:U));rwa[lpw,Nat.cast_ofNat] at this
 set q4:=x^(-(1/4:V));G:0<q4:=t2_f d _;set w:=8*(3:V)^n*q4
 l ht:∀a∈A,f*∑M∈SX.filter (λ M=>vv (b+1) M=a),(M:V)⁻¹<=
   ((2:V)^ps a (b+1))⁻¹*(a (fl b):V)+((2:V)^ps a (b+1))⁻¹+w*(3/4)^ps a (b+1):=by
  intro a ha;set T:=SX.filter (λ M=>vv (b+1) M=a);rcases mem_image.1 ha with ⟨Mw,Y,B⟩;let a':=λ i:Fin b=>a i.castSucc;set s:=ps a (b+1);set s':=ps a' b;set e:=a (fl b);set c:V:=2^s;G:0<c:=by ds[c];po
  l W:1<=e:=y a ha (fl b);l P:s=s'+e:=t2_R a;set C:V:=3^b*((2:V)^s')⁻¹;l hC:0<C:=by ds[C];po
  set r:=(x/2)/C;set h:=((2:V)^e/8)/C;set t:=max (max r h) M_lo;set p:=x*2^e/(3*C);l m:0<t:=hMlo.trans_le (le_max_right _ _);G:0<r:=by ds[r];po
  G:0<h:=by ds[h];po
  G:0<p:=by ds[p];po
  l F:∀M∈T,t<=M/\(M:V)<=p:=λ M hM=>by
   rcases k1 hM with ⟨hc,E⟩;z j:=hE' M (k1 hc).1;z Q:=j.2.1;l h9:Nat.find Q=b+1:=by have:=j.2.2.1;unfold passTime at this;simpa[Q] using this
   G:(sy^[b+1] M:V)<=x:=h9 ▸ Nat.find_spec Q;G:x<(sy^[b] M:V):=lt_of_not_ge (Nat.find_min Q (by om:b<Nat.find Q));z h8:=t2_S (b+1) M;rw[E] at h8
   l h0:(M:V)<=p:=(ldi bp).2 <| by
    l h1:(3:V)^(b+1)*c⁻¹*M<=x:=by ll[show (0:V)<=t2_e (b+1) a by po]
    l e1:(M:V)*(3*C)=((3:V)^(b+1)*c⁻¹*M)*2^e:=by
      so[C,c,P,pow_succ (3:ℝ) b,pa (2:ℝ) s' e];field_simp
    rw[e1];J t2_n h1 bp
   l h3:vv b M=a':=by ext i;ds[a'];rw[<-E];rfl
   z I:=t2_S b M;rw[h3] at I;change (sy^[b] M:V)=C*M+t2_e b a' at I;z:=(t2_T b a').trans h3m;G:x/2<=C*M:=by li
   l h2:h<=M:=(dli hC).2 <| by
    l hp2:1<=sy^[b+1] M:=by z:=t2_z j.1 (b+1);om
    G:sy^[b+1] M*2^e=3*sy^[b] M+1:=by
      rw[isa,show e=v2 (3*sy^[b] M+1) by so[e,<- E,valVec,Fin.val_last],t2_ai]
    G:(2:V)^e<=4*sy^[b] M:=by
      mc (show 2^e<=4*sy^[b] M by
        z:=Nat.le_mul_of_pos_left (2^e) hp2;z:=t2_z j.1 b;om)
    li
   J ⟨max_le (max_le ((dli hC).2 bl) h2) j.2.2.2,h0⟩
  l D:t<=p:=(F Mw (k2 ⟨Y,B⟩)).1.trans (F Mw (k2 ⟨Y,B⟩)).2;set q:=2^(s+1)*3^k
  l R:∀u∈T,∀v∈T,u≡v [MOD q]:=λ u hu v hv=>by
   rcases k1 hu with ⟨huS,hua⟩;rcases k1 hv with ⟨h6,h4⟩;rcases k1 huS with ⟨huE,huX⟩;rcases k1 h6 with ⟨h7,h5⟩
   J (Nat.modEq_and_modEq_iff_modEq_mul (((by nm:Nat.Coprime 2 3).pow_left _).pow_right _)).1
    ⟨by have:=t2_aM (hE' u huE).1 (hE' v h7).1 (hua.trans h4.symm);rwa[hua] at this,
     by rw[<-ZMod.natCast_eq_natCast_iff,huX,h5]⟩
  z:=t2_i (t2_aE (Nat.mul_pos np2 np2) m D F R) (by po:(0:V)<=f)
  G:f*((q:V)⁻¹*log (p/t))<=c⁻¹*e:=by
   l N:p/t<=2^(e+1):=
    (t2_I bp bp ((le_max_left _ _).trans (le_max_left _ _))).trans <| by
      rw[show p/r=(2:V)^(e+1)/3 by so[p,r,pow_succ];field_simp [d.ne',hC.ne']];ll[show (0:V)<=2^(e+1) by po]
   l S:log (p/t)<=2*e:=by
    z h1:=lg (div_pos (m.trans_le D) m) N;rw[lpw] at h1;push_cast at h1;G:(1:V)<=e:=by mc W
    mm[log_two_lt_d9]
   rw[<-ma,show f*(q:V)⁻¹=(1/2)*c⁻¹ by so[f,c,q];pc;rw[pow_succ];field_simp];ll[t2_i S (by po:(0:V)<=(1/2)*c⁻¹)]
  G:f*t⁻¹<=c⁻¹+w*(3/4)^s:=by
   bc hle: c<=x^(1/2:V)
   . l h1:f*t⁻¹<=c⁻¹:=(t2_i (ia hMlo (le_max_right _ _)) bp).trans <| by
       rw[mli hMlo,imd,ldi bp];J (t2_i hle bp).trans (by rw[mc2];J hc1)
     ll[show (0:V)<=w*(3/4)^s by ds[w];po]
   . l hb:x^(1/2:V)<c:=lt_of_not_ge hle
     G:f*t⁻¹<=8*3^n*c⁻¹:=
       (t2_i (ia bp ((le_max_right _ _).trans (le_max_left _ _))) bp).trans <| by
         rw[show f*h⁻¹=8*(3^k*3^b)*c⁻¹ by so[f,h,C,c,P,pa];field_simp];G:(3:V)^k*3^b<=3^n:=by rw[<-pa];J t2_J (by ds[k];om)
         gcongr
     have:(1/2)*log x<=s*log 2:=by
       have:=lg (t2_f d _) hb.le;rwa[lr d,lpw] at this
     l hp2:c⁻¹<=q4*(3/4)^s:=(lli bp (mul_pos (t2_f d _) bp)).1 <| by
       so[c]
       rw[log_inv,lm (t2_f d _).ne' bp,lr d,lpw,lpw,
           show log (3/4:V)=log (3/2)-log 2 by rw[<-ld bn bn];nm]
       mm[t2_G s]
     z:=t2_i hp2 (by po:(0:V)<=8*3^n);so[w];ll[show (0:V)<=c⁻¹ by po]
  ll[mul_add f t⁻¹ ((q:V)⁻¹*log (p/t))]
 G:∑a∈A,(3/4:V)^ps a (b+1)<=3^(b+1):=by
  simp_rw[t2_u,<-prod_pow_eq_pow_sum]
  simpa using t2_7 A y (λ _ v=>(3/4:V)^v) (λ _=>3) (λ _ _=>by po)
   λ _ K=>(t2_6 bn bn K).trans bn
 calc _<=(∑a∈A,((2:V)^ps a (b+1))⁻¹*(a (fl b):V))+
       (∑a∈A,((2:V)^ps a (b+1))⁻¹)+w*∑a∈A,(3/4:V)^ps a (b+1):=by
         rw[ms,<-sum_add_distrib,<-sum_add_distrib];J ss ht
  _<=2+1+8*3^(n+(b+1))/x^(1/4:V):=by
       G:w*3^(b+1)=8*3^(n+(b+1))/x^(1/4:V):=by
         so[w,q4];rw[pa,rpow_neg d.le];rg
       G:0<=w:=by ds[w];po
       mm[t2_aQ A y,t2_aq A y]
  _<=4:=by ll[(div_le_one (t2_f d _)).2 hc2]
private def t2_a (x:V):U:=⌊log x/(10*log 2)⌋₊
private def t2_c (x:V):U:=⌊log x/100000⌋₊
private def t2_g (x:V) (k:U) (a:Fin k->U):Prop:=∀ j ≤ k,|((ps a j:U):V)-2*j| < (log x)^(3/5:V)
private def t2_v (x:V) (k:U):Fs (Fin k->U):=
 (Fintype.piFinset (λ _:Fin k=>Icc 1 (2*k+⌈(log x)^(3/5:V)⌉₊))).filter (t2_g x k)
private abbrev t2_B (x y:V):V:=log (y/x)/log (4/3)+(log x)^(4/5:V)
private abbrev t2_w (x y:V):V:=log (y^ax/x)/log (4/3)-(log x)^(4/5:V)
private def t2_o (x y:V):Fs U:=Icc ⌈t2_B x y⌉₊ ⌊t2_w x y⌋₊
private abbrev t2_V (x:V):V:=exp (log x+t2_c x*log (4/3)-(log x)^(7/10:V))
private abbrev t2_ar (x:V):V:=exp (log x+t2_c x*log (4/3)+(log x)^(7/10:V))
private def t2_q (x:V) (E:U->Prop):Fs U:=
 (Icc ⌈t2_V x⌉₊ ⌊t2_ar x⌋₊).filter (λ M=>M % 2=1/\HasPass x M/\pt x M=t2_c x/\E (pl x M))
private def t2_h (x:V) (E:U->Prop) (n:U):V:=
 let k:=n-t2_c x
 3^k*∑a∈t2_v x k,((2:V)^ps a k)⁻¹*
  ∑M∈(t2_q x E).filter (λ M:U=>(M:zm (3^k))=oz k k a),(M:V)⁻¹
private def t2_N (x:V) (E:U->Prop):V:=
 3^t2_c x*∑M∈t2_q x E,sp (t2_c x) (M:zm (3^t2_c x))*(M:V)⁻¹
private lemma t2_W {x:V} {E:U->Prop} {M:U} (h:M∈t2_q x E):t2_V x<=M/\(M:V)<=t2_ar x/\M % 2=1/\HasPass x M/\pt x M=t2_c x/\E (pl x M):=by
 unfold t2_q at h;rw[mf,mi] at h;J ⟨(nlc _).trans (t2_r h.1.1),(t2_r h.1.2).trans (nfl bp),h.2⟩
private lemma t2_H {x:V} {k:U} {a:Fin k->U}:a∈t2_v x k↔(∀i,1<=a i)/\t2_g x k a:=by
 unfold t2_v;rw[mf,Fintype.mem_piFinset]
 rf ⟨λ⟨h1,h2⟩=>⟨λ i=>(mem_Icc.1 (h1 i)).1,h2⟩,λ⟨h1,h2⟩=>⟨λ i=>mem_Icc.2 ⟨h1 i,?_⟩,h2⟩⟩
 G:(a i:V)<=ps a k:=by mc (by rw[t2_u];J single_le_sum (λ _ _=>Nat.zero_le _) (mu0 i))
 mc (show (a i:V)<=((2*k+⌈(log x)^(3/5:V)⌉₊:U):V) by
  pc;ll[(abs_lt.1 (h2 k le_rfl)).2,nlc ((log x)^(3/5:V))])
private lemma t2_s:(69/100:V)<log 2:=by ll[log_two_gt_d9]
private lemma t2_C:log 2<7/10:=by ll[log_two_lt_d9]
private lemma t2_8:log 3<(8/5)*log 2:=by
 z h:=log_lt_log (by po:(0:V)<3^10) (by nm:(3:V)^10<2^16);rw[lpw,lpw] at h;push_cast at h;li
private lemma t2_x:(1/4:V)<=log (4/3):=by have:=t2_af (t:=(4/3:V)) bn;norm_num at this;J this
private lemma t2_D:log (4/3:V)<=1/3:=by have:=log_le_sub_one_of_pos (x:=(4/3:V)) bn;norm_num at this;J this
private lemma t2_l:0<log (4/3:V):=by ll[t2_x]
private lemma t2_as:log (4/3:V)=2*log 2-log 3:=by
 rw[ld bn bn,show (4:V)=2^(2:U) by nm,lpw];pc;rfl
private lemma t2_9 {a b x:V} (ha:0<a) (hx:0<x) {k:U} (h:k*log a<=b*log x):a^k<=x^b:=by
 rw[rdp hx,<-exp_log (pow_pos ha k),lpw];J ele bl
private lemma t2_aS {x:V} (hx:1<=x):(2:V)^t2_a x<=x^(1/10:V):=
 t2_9 bn (zero_lt_one.trans_le hx) <| by
  unfold t2_a;l hl2:0<log 2:=by ll[t2_s]
  z a:=t2_n (nfl (div_nonneg (log_nonneg hx) bp:0<=log x/(10*log 2))) hl2.le;rwa[show log x/(10*log 2)*log 2=(1/10)*log x by field_simp [hl2.ne']] at a
private lemma t2_O {x:V} (hx:1<=x):(3:V)^t2_a x<=x^(4/25:V):=
 t2_9 bn (zero_lt_one.trans_le hx) <| by
  unfold t2_a;l hl2:0<log 2:=by ll[t2_s]
  z a:=t2_n (nfl (div_nonneg (log_nonneg hx) bp:0<=log x/(10*log 2)))
   (show (0:V)<=8/5*log 2 by po)
  rw[show log x/(10*log 2)*(8/5*log 2)=(4/25)*log x by field_simp [hl2.ne'];rg] at a;mm[t2_8,t2_G ⌊log x/(10*log 2)⌋₊]
private lemma t2_at {x:V} (hx:1<=x):(3:V)^t2_c x<=x^(1/50000:V):=
 t2_9 bn (zero_lt_one.trans_le hx) <| by
  unfold t2_c;z h1:=nfl (div_nonneg (log_nonneg hx) bn:0<=log x/100000);mm[t2_8,t2_C,log_nonneg (by nm:(1:V)<=3)]
private lemma t2_au (n:U):(27/32:V)^n<=exp (-(1/10:V)*n):=by
 l h:(27/32:V)<=exp (-(1/10:V)):=by ll[add_one_le_exp (-(1/10:V))]
 calc _<=(exp (-(1/10:V)))^n:=pow_le_pow_left₀ bn h n
  _=_:=by rw[<-exp_nat_mul];ring_nf
private lemma t2_av (C a b:V) (h:a<b):∀ᶠ x:V in atTop,C*x^a<=x^b:=by
 filter_upwards [(tendsto_rpow_atTop (sub_pos.2 h)).eventually (eventually_ge_atTop (max C 1)),eventually_gt_atTop (0:V)] with x hx hx0
 J (t2_n ((le_max_left C 1).trans hx) (t2_j hx0.le a)).trans_eq (by rw[<-rpow_add hx0,sub_add_cancel])
private structure t2_k (x:V):Prop where
 x1:1<x
 x0:0<x
 hL:1000000<=log x
 Lp:0<log x
 L1:1<=log x
 nL:log x/8<=t2_a x
 n1:1<=t2_a x
 nU:(t2_a x:V)<=log x
 m1:1<=t2_c x
 mL:log x/200000<=t2_c x
 mU:(t2_c x:V)<=log x/100000
 hch:4*(log x)^3<=exp ((1/32:V)*(log x)^(1/5:V))
 hgm:18*(log x)^2<=x^(1/80:V)
 h35:3<=(log x)^(3/5:V)
 h37:3*(log x)^(3/5:V)<=(log x)^(7/10:V)
 h74:16*(log x)^(7/10:V)<=(log x)^(4/5:V)
 h41:1000000*(log x)^(4/5:V)<=log x
 h8:8*x^((4/25:V)+1/50000)<=x^(1/4:V)
private lemma t2_aT:∀ᶠ x:V in atTop,t2_k x:=by
 l f:∀ᶠ x:V in atTop,4*(log x)^3<=exp ((1/32:V)*(log x)^(1/5:V)):=by
  filter_upwards [((tendsto_exp_mul_div_rpow_atTop (15:V) (1/32) bn).comp
   ((tendsto_rpow_atTop (by nm:(0:V)<1/5)).comp tendsto_log_atTop)).eventually (eventually_ge_atTop (4:V)),
   tendsto_log_atTop.eventually (eventually_ge_atTop (1:V))] with x hx hL
  l i:0<log x:=by li
  l q:((log x)^(1/5:V))^(15:V)=(log x)^3:=by
   rw[<-rm i.le,show (1/5:V)*15=((3:U):V) by nm,rnc]
  change 4<=exp ((1/32)*(log x)^(1/5:V))/((log x)^(1/5:V))^(15:V) at hx;rwa[q,ldi bp] at hx
 l e:∀ᶠ x:V in atTop,18*(log x)^2<=x^(1/80:V):=by
  filter_upwards [((tendsto_exp_mul_div_rpow_atTop (2:V) (1/80) bn).comp tendsto_log_atTop).eventually
   (eventually_ge_atTop (18:V)),eventually_gt_atTop (1:V)] with x hx hx1
  z j:=t2_f (log_pos hx1) 2;z c:=t2_n hx j.le;ds[Function.comp_apply] at c
  rw[div_mul_cancel₀ _ j.ne',mc2 (1/80:V),<-rdp (zero_lt_one.trans hx1),
    show (log x)^(2:V)=(log x)^2 by rw[show (2:V)=((2:U):V) by nm,rnc]] at c
  J c
 let g C a b h:=tendsto_log_atTop.eventually (t2_av C a b h)
 filter_upwards [eventually_gt_atTop (1:V),tendsto_log_atTop.eventually (eventually_ge_atTop (1000000:V)),f,e,
  g 3 0 (3/5) bn,g 3 (3/5) (7/10) bn,g 16 (7/10) (4/5) bn,
  g 1000000 (4/5) 1 bn,t2_av 8 ((4/25:V)+1/50000) (1/4) bn]
  with x h1 c h6 h7 h8' h9 h10 h11 h14
 rw[rpow_one] at h11;rw[rpow_zero,mul_one] at h8';l k:0<x:=zero_lt_one.trans h1;l d:0<log x:=by li
 z:=t2_I d.le (by ll[t2_s]:(0:V)<10*log 2) (by ll[t2_C]:10*log 2<=7);l n:log x/8<=t2_a x:=by unfold t2_a;ll[Nat.lt_floor_add_one (log x/(10*log 2))]
 l m:(t2_a x:V)<=log x:=by
  unfold t2_a;J (nfl (div_nonneg d.le (by ll[t2_s]))).trans (div_le_self d.le (by ll[t2_s]))
 l p:log x/200000<=t2_c x:=by unfold t2_c;ll[Nat.lt_floor_add_one (log x/100000)]
 J ⟨h1,k,c,d,by li,n,by mc (show (1:V)<=t2_a x by li),m,
  by mc (show (1:V)<=t2_c x by li),p,nfl bl,h6,h7,h8',h9,h10,h11,h14⟩
private structure t2_p (x y:V):Prop where
 yl:x^ax<=y
 y1:1<y
 y0:0<y
 ya:y<=y^ax
 ya3:y^ax<=x^(ax^3)
 lyL:log x<=log y
 lxy:(ax-1)*log x<=log (y/x)
 lyx:log (y^ax/x)<=(ax^3-1)*log x
private lemma t2_aw {x y:V} (hx:t2_k x) (h1:x^ax<=y) (h2:y<=x^(ax^2)):t2_p x y:=by
 l c:(1:V)<ax:=by nma
 l b:1<y:=ll2 (one_lt_rpow hx.x1 bl) h1;l a:0<y:=zero_lt_one.trans b;G:ax*log x<=log y:=by rw[<-lr hx.x0];J lg (t2_f hx.x0 _) h1
 G:log y<=ax^2*log x:=by rw[<-lr hx.x0];J lg a h2
 rf ⟨h1,b,a,(rpow_one y).symm.trans_le (t2_m b.le c.le),
  (rpow_le_rpow a.le h2 bl).trans_eq (by rw[<-rm hx.x0.le];congr 1),by mm[hx.Lp],?_,?_⟩
 . rw[ld a.ne' hx.x0.ne'];li
 . rw[ld (t2_f a _).ne' hx.x0.ne',lr a];mm[show ax*(ax^2*log x)=ax^3*log x by rg]
private lemma t2_X {x y:V} (hx:t2_k x) (hy:t2_p x y):(t2_b y).Nonempty/\|lw (t2_b y)-((ax-1)/2)*log y|<=1/\((ax-1)/4)*log y<=lw (t2_b y)/\1<=lw (t2_b y)/\∑r∈(range (2^(3*t2_a x))).filter (· % 2=1),|lp (t2_b y) (λ N=>N % 2^(3*t2_a x)=r)-((2:V)^(3*t2_a x-1))⁻¹|<=1*((2:V)^(3*t2_a x))⁻¹:=by
 set W:=lw (t2_b y);set f:=3*t2_a x;set q:=2^f;set d:=(range q).filter (· % 2=1);z D:=t2_3 hy.y1.le hy.ya
 rw[ld (t2_f hy.y0 _).ne' hy.y0.ne',lr hy.y0,
   show (1/2:V)*(ax*log y-log y)=((ax-1)/2)*log y by rg] at D
 change |W-((ax-1)/2)*log y|<=1 at D;G:4<=((ax-1)/4)*log y:=by rw[show (ax-1)/4=1/4000 by nma];ll[hx.hL,hy.lyL]
 l A:((ax-1)/4)*log y<=W:=by ll[(al1 D).1]
 l p:0<W:=by li
 l B:1<=W:=by li
 rf ⟨by by_contra h;rw[not_nonempty_iff_eq_empty] at h;simp[W,logWeight,h] at p,D,A,B,?_⟩
 l j:0<q:=np2;l v:(0:V)<q:=ncp j;l s:2∣q:=dvd_pow_self 2 (by so[f];z:=hx.n1;om);G:q=2*2^(f-1):=by so[q];rw[<-pow_succ',Nat.sub_add_cancel (by so[f];z:=hx.n1;om)]
 l C:d.card=2^(f-1):=by
  l R:d=(range (2^(f-1))).image (λ k=>2*k+1):=by
   ext r;so[d,mf,mem_range,mem_image]
   J ⟨λ⟨hr,ho⟩=>⟨r/2,by om,by om⟩,λ⟨k,hk,e⟩=>⟨by om,by om⟩⟩
  rw[R,card_image_of_injective _ λ _ _ h=>by om,card_range]
 set g:U->V:=λ r=>∑n∈(Icc ⌈y⌉₊ ⌊y^ax⌋₊).filter (λ n=>n % q=r),(n:V)⁻¹
 l P:∑r∈d,g r=W:=by
  rw[sum_fiberwise_eq_sum_filter (Icc ⌈y⌉₊ ⌊y^ax⌋₊) d (· % q)];unfold W logWeight t2_b logWin
  rf sc (by
   ext n;so[d,mf,mem_range]
   J ⟨λ⟨a,_,c⟩=>⟨a,by rw[<-Nat.mod_mod_of_dvd n s,c]⟩,
       λ⟨a,b⟩=>⟨a,Nat.mod_lt n j,by rw[Nat.mod_mod_of_dvd n s,b]⟩⟩) λ _ _=>rfl
 l M:1<=⌈y⌉₊:=Nat.lt_ceil.2 (by simpa using hy.y0);G:(⌈y⌉₊:V)⁻¹<=y⁻¹:=ia hy.y0 (nlc y)
 l m:∀r1∈d,∀r2∈d,|g r1-g r2|<=y⁻¹:=by
  l u:∀r1∈d,∀r2∈d,g r2<=g r1+(⌈y⌉₊:V)⁻¹:=
   λ r1 t r2 h2=>t2_2 j (mem_range.1 (k1 t).1) (mem_range.1 (k1 h2).1) M
  intro r1 t r2 h2;rw[abs_le];constructor<;>ll[u r1 t r2 h2,u r2 h2 r1 t]
 l Q:∀r∈d,|lp (t2_b y) (λ N=>N % q=r)-((2:V)^(f-1))⁻¹|<=y⁻¹:=λ r hr=>by
  l F:lp (t2_b y) (λ N=>N % q=r)=g r/W:=by
   unfold logProb;congr 1
   rf sc ?_ λ _ _=>rfl
   ext N;so[t2_b,logWin,mf]
   J ⟨λ⟨⟨a,_⟩,b⟩=>⟨a,b⟩,λ⟨a,b⟩=>⟨⟨a,by rw[<-Nat.mod_mod_of_dvd N s,b,(k1 hr).2]⟩,b⟩⟩
  set c:V:=2^(f-1);l i:0<c:=by ds[c];po
  l w:(d.card:V)=c:=by so[c];mc C
  l t:|g r-c⁻¹*W|<=y⁻¹:=by
   rw[show g r-c⁻¹*W=c⁻¹*∑r'∈d,(g r-g r') by
      rw[ssd,sum_const,nsmul_eq_mul,w,P];field_simp [i.ne'],
     abs_mul,aop (inv_pos.2 i)]
   J (t2_i ((ass _ _).trans (t2_t λ r' hr'=>m r hr r' hr')) (in2 i.le)).trans_eq
    (by rw[w];field_simp [i.ne'])
  rw[F,show g r/W-c⁻¹=(g r-c⁻¹*W)/W by field_simp [p.ne',i.ne'],abs_div,aop p];J (t2_I (abs_nonneg _) zero_lt_one B).trans (by simpa using t)
 l E:(q:V)<=x^(3/10:V):=by
  rw[show (q:V)=((2:V)^t2_a x)^3 by so[q,f];pc;rw[<-pow_mul,mc2]]
  J (pow_le_pow_left₀ bp (t2_aS hx.x1.le) 3).trans_eq
   (by rw[<-rnc,<-rm hx.x0.le];congr 1;nm)
 G:(q:V)^2<=y:=
  ((pow_le_pow_left₀ v.le E 2).trans_eq (show (x^(3/10:V))^2=x^(3/5:V) by
   rw[<-rnc,<-rm hx.x0.le];congr 1;nm)).trans
   ((t2_m hx.x1.le (by nma)).trans hy.yl)
 rf (t2_t Q).trans ?_
 rw[one_mul,C,show ((2:V)^f)=(q:V) by simp[q]];l I:((2^(f-1):U):V)<=q:=by mc (by om:2^(f-1)<=q)
 rf (t2_n I (in2 hy.y0.le)).trans ?_
 rw[<-div_eq_mul_inv,dli hy.y0,mc2,<-div_eq_mul_inv,ldi v];ll[show (q:V)*q=q^2 by rg]
private lemma t2_ax {x y:V} (hx:t2_k x) (hy:t2_p x y):lp (t2_b y) (λ N=>¬ HasPass x N)<=11*x^(-(1/25600:V)):=by
 obtain ⟨g,_,_,_,c⟩:=t2_X hx hy;set b:=t2_a x
 l d:∀N∈t2_b y,¬ HasPass x N->(1/10:V)*b<=|((ps (vv b N) b:U):V)-2*b|:=λ N hN hnot=>by
  G:(ps (vv b N) b:V)<=(19/10)*b:=by
   by_contra hgt;push Not at hgt;apply hnot;rf ⟨b,?_⟩
   obtain ⟨j,f,_⟩:=t2_Z (t2_f hy.y0 _).le hN;l e:(0:V)<N:=hy.y0.trans_le j;l i:(N:V)<=x^(ax^3):=f.trans hy.ya3;rw[t2_S]
   G:2*x^(4/25:V)<=x:=by
    z:=t2_m hx.x1.le (by nm:(4/25:V)<=4/25+1/50000);z m:=t2_m hx.x1.le (by nm:(1/4:V)<=1);rw[rpow_one] at m;ll[hx.h8,t2_j hx.x0.le (4/25:V)]
   G:t2_e b (vv b N)<=x/2:=by ll[(t2_T b (vv b N)).trans (t2_O hx.x1.le)]
   G:(3:V)^b*((2:V)^ps (vv b N) b)⁻¹*N<=x/2:=(lli bp (div_pos hx.x0 two_pos)).1 <| by
    G:log N<=ax^3*log x:=by rw[<-lr hx.x0];J lg e i
    G:ax^3<=1004/1000:=by nma
    rw[lm bp e.ne',lm bp bp,log_inv,lpw,lpw,ld hx.x0.ne' bn];mm[hx.nL,hx.Lp,t2_s,t2_C,t2_8,hx.hL]
   li
  ll[neg_le_abs (((ps (vv b N) b:U):V)-2*b)]
 z:=(al1 (prop_1_10 b (t2_b y) g (λ N hN=>(k1 hN).2) 1 zero_le_one c
  (λ a=>(1/10:V)*b<=|((ps a b:U):V)-2*b|))).2
 z h:=geom2_chernoff b hx.n1 ((1/10:V)*b) bp;l k:(b:V)≠0:=(ncp hx.n1).ne'
 rw[show ((1/10:V)*b)^2/b=(1/100)*b by field_simp [k];rg,
   min_eq_left (by ll[t2_G b]),
   show -(1/32:V)*((1/100)*b)=-(1/3200)*b by rg] at h
 G:exp (-(1/3200:V)*b)<=x^(-(1/25600:V)):=by
  rw[rdp hx.x0];J ele (by ll[hx.nL])
 G:(27/32:V)^b<=x^(-(1/25600:V)):=
  (t2_au _).trans <| by rw[rdp hx.x0];J ele (by ll[hx.nL,hx.Lp])
 ll[t2_L d]
private lemma t2_ay {x:V} (hx:t2_k x):H (t2_a x) (λ a=>if ¬ t2_g x (t2_a x) a then 1 else 0)<=(2*(log x)^2)⁻¹/\∀y,t2_p x y->lp (t2_b y) (λ N=>¬ t2_g x (t2_a x) (vv (t2_a x) N))<=((log x)^2)⁻¹:=by
 set L:=log x;l e:0<L:=hx.Lp;set b:=t2_a x;set k:=L^(3/5:V);set r:=exp (-(1/32:V)*L^(1/5:V));let d:U->(Fin b->U)->V:=λ j a=>if k<=|((ps a j:U):V)-2*j| then 1 else 0;let g:(Fin b->U)->V:=λ a=>if ¬ t2_g x b a then 1 else 0
 l B:H b g<=(2*L^2)⁻¹:=by
  l u:∀a,g a<=∑j∈Icc 1 b,d j a:=λ a=>by
   bc hb: t2_g x b a
   . so[g,hb,not_true_eq_false,↓reduceIte]
     J sum_nonneg λ _ _=>by ds[d];si<;>nm
   . so[g,hb,not_false_eq_true,↓reduceIte]
     unfold t2_g at hb;push Not at hb;rcases hb with ⟨j,n,i⟩
     l w:1<=j:=by
      by_contra h0
      l A:j=0:=by om
      subst A;so[psum,Nat.not_lt_zero,↓reduceIte,sum_const_zero,Nat.cast_zero,mul_zero,sub_zero,abs_zero] at i;ll[t2_f e (3/5:V)]
     l h1:(1:V)=d j a:=by simp[d,k,L,i]
     J h1.trans_le (single_le_sum (f:=λ j=>d j a) (λ _ _=>by ds[d];si<;>nm) (mem_Icc.2 ⟨w,n⟩))
  l t:H b g<=∑j∈Icc 1 b,H b (d j):=by
   rw[<-t2_4 b _ _ 1 λ _ _ _=>by ds[d];si<;>nm]
   J E_geom2_mono (λ _=>by ds[g];si<;>nm) u
    ⟨b,λ _=>(t2_t (c:=1) λ _ _=>by ds[d];si<;>nm).trans (by simp[Nat.card_Icc])⟩
  l s:∀j∈Icc 1 b,H b (d j)<=2*r:=λ j hj=>by
   rw[mi] at hj
   l p:H b (d j)=H j (λ a=>if k<=|((ps a j:U):V)-2*j| then 1 else 0):=by
    rw[<-t2_Q hj.2];J ca (H b) (funext λ a=>by ds[d];rw[t2_A hj.2 a le_rfl])
   rw[p]
   G:L^(1/5:V)<=min (k^2/j) k:=le_min (by
    rw[show k^2=L^(6/5:V) by so[k];rw[<-rnc,<-rm e.le];congr 1;nm]
    J (show L^(1/5:V)=L^(6/5:V)/L by rw[<-rpow_sub_one e.ne'];congr 1;nm).trans_le
     (t2_I (t2_j e.le _) (ncp hj.1) ((t2_r hj.2).trans hx.nU)))
    (t2_m hx.L1 bn)
   J (geom2_chernoff j hj.1 k (t2_j e.le _)).trans (t2_i (ele bl) bn)
  calc _<=(b:V)*(2*r):=by simpa[Nat.card_Icc] using t.trans (t2_t s)
   _<=2*L*r:=by mm[show 0<r from exp_pos _,hx.nU]
   _<=(2*L^2)⁻¹:=by
        so[r]
        rw[show -(1/32:V)*L^(1/5:V)=-((1/32)*L^(1/5:V)) by rg,exp_neg,
         mli (exp_pos _),imd,ldi bp,show 2*L*(2*L^2)=4*L^3 by rg]
        J hx.hch
 rf ⟨B,λ y hy=>?_⟩
 obtain ⟨v,_,_,_,m⟩:=t2_X hx hy;z q:=(al1 (prop_1_10 b (t2_b y) v (λ N hN=>(k1 hN).2) 1 zero_le_one m (λ a=>¬ t2_g x b a))).2
 G:lp (t2_b y) (λ N=>¬ t2_g x b (vv b N))-H b g<=(3*1+6)*(27/32:V)^b:=by
  rw[ca (H b) (funext λ a=>by ds[g];bc h: t2_g x b a<;>simp[h] :
   g=λ a=>@ite _ (¬ t2_g x b a) (Classical.propDecidable _) (1:V) 0)]
  J q
 l h1:(27/32:V)^b<=x^(-(1/80:V)):=
  (t2_au _).trans <| by rw[rdp hx.x0];J ele (by ll[hx.nL])
 G:9*x^(-(1/80:V))<=(2*L^2)⁻¹:=by
  rw[rpow_neg hx.x0.le,mli (t2_f hx.x0 _),imd,ldi bp];ll[hx.hgm]
 G:(2*L^2)⁻¹+(2*L^2)⁻¹=(L^2)⁻¹:=by field_simp [e.ne'];rg
 li
private lemma t2_E {x y:V} (hx:t2_k x) (hy:t2_p x y) {N:U} (hN:N∈t2_b y) (hg:t2_g x (t2_a x) (vv (t2_a x) N)) {j:U} (hj:j<=t2_a x):|log (sy^[j] N:V)-(log N-j*log (4/3))|<=(log x)^(3/5:V):=by
 set L:=log x;l c:0<L:=hx.Lp;set m:=L^(3/5:V);set s:=ps (vv j N) j;set d:=(s:V)-2*j;l f:x^ax<=N:=hy.yl.trans (t2_Z (t2_f hy.y0 _).le hN).1;l k:(0:V)<N:=(t2_f hx.x0 _).trans_le f;G:ax*L<=log N:=by rw[<-lr hx.x0];J lg (t2_f hx.x0 _) f
 l g:ps (vv (t2_a x) N) j=s:=(t2_A hj (vv (t2_a x) N) le_rfl).symm;have: -m<d/\d<m:=by have:=hg j hj;rw[g] at this;J abs_lt.1 this
 set a:V:=3^j*((2:V)^s)⁻¹*N;l b:0<a:=by ds[a];po
 l e:log a=log N-j*log (4/3)-d*log 2:=by
  so[a];rw[lm bp k.ne',lm bp bp,log_inv,lpw,lpw,t2_as];so[d];rg
 G:t2_e j (vv j N)<=a:=
  ((t2_T j _).trans (t2_J hj)).trans <| (t2_O hx.x1.le).trans <|
   (lli (t2_f hx.x0 _) b).1 <| by
    rw[lr hx.x0,e]
    G:(j:V)<=L/(10*log 2):=
     (t2_r hj).trans (nfl (div_nonneg c.le (by ll[t2_s])))
    z:=t2_I c.le (by nm:(0:V)<20/3) (by ll[t2_s]:(20/3:V)<=10*log 2);G:(1:V)<ax:=by nma
    G:(j:V)*log (4/3)<=(1/20)*L:=by mm[t2_D,t2_l,t2_G j]
    G:d*log 2<=m*(7/10):=by mm[t2_s,t2_C,t2_f c (3/5:V)]
    mm[hx.h37,hx.h74,hx.h41,c]
 z:=t2_S j N;z h:=lg b (by ll[show (0:V)<=t2_e j (vv j N) by po]:a<=sy^[j] N)
 l i:log (sy^[j] N:V)<=log 2+log a:=by
  rw[<-lm bn b.ne'];J lg (by ll[show (0:V)<=t2_e j (vv j N) by po]) bl
 rw[e] at h i;rw[abs_le];constructor<;>mm[t2_s,t2_C,hx.h35]
private lemma t2_az {x y:V} (hx:t2_k x) (hy:t2_p x y) {N:U} (hN:N∈t2_b y) (hg:t2_g x (t2_a x) (vv (t2_a x) N)):(HasPass x N/\1<=pt x N/\pt x N<=t2_a x)/\(y*exp ((log x)^(4/5:V))<=N->(N:V)<=y^ax*exp (-((log x)^(4/5:V)))->pt x N∈t2_o x y):=by
 set L:=log x;l i:0<L:=hx.Lp;set e3:=L^(3/5:V);set k:=L^(4/5:V);obtain ⟨s,r,g⟩:=t2_Z (t2_f hy.y0 _).le hN;l f:(0:V)<N:=hy.y0.trans_le s;l h:∀j,(0:V)<sy^[j] N:=t2_aj g
 l a:(sy^[t2_a x] N:V)<=x:=(lli (h _) hx.x0).1 <| by
  z h1:=(al1 (t2_E hx hy hN hg le_rfl)).2;G:log N<=ax^3*L:=by rw[<-lr hx.x0];J lg f (r.trans hy.ya3)
  G:ax^3<=1004/1000:=by nma
  mm[hx.nL,t2_x,hx.h37,hx.h74,hx.h41]
 l b:HasPass x N:=⟨t2_a x,a⟩;set T:=pt x N;l d:T=Nat.find b:=by so[T,passTime,dl b]
 l c:T<=t2_a x:=d ▸ Nat.find_min' b a
 l e:1<=T:=by
  by_contra h0
  l q:T=0:=by om
  G:(N:V)<=x:=by z h1:=Nat.find_spec b;rw[<-d,q] at h1;simpa using h1
  G:x<y:=((rpow_one x).symm.trans_lt (rpow_lt_rpow_of_exponent_lt hx.x1 (by nma))).trans_le hy.yl;li
 rf ⟨⟨b,e,c⟩,λ hNlo hNhi=>?_⟩
 z:=lg (h _) (d ▸ Nat.find_spec b);z:=log_lt_log hx.x0 (lt_of_not_ge (Nat.find_min b (by om:T-1<Nat.find b)));z:=(al1 (t2_E hx hy hN hg c)).1;z n:=(al1 (t2_E hx hy hN hg (by om:T-1<=t2_a x))).2;rw[Nat.cast_sub e,Nat.cast_one] at n
 G:log (y/x)+k<=log N-L:=by
  have:=lg (mul_pos hy.y0 (exp_pos _)) hNlo;rw[lm hy.y0.ne' (exp_pos _).ne',log_exp] at this;rw[ld hy.y0.ne' hx.x0.ne'];li
 G:log N-L<=log (y^ax/x)-k:=by
  have:=lg f hNhi;rw[lm (t2_f hy.y0 _).ne' (exp_pos _).ne',log_exp] at this;rw[ld (t2_f hy.y0 _).ne' hx.x0.ne'];li
 l p:t2_B x y<=T:=by
  l h1:(log (y/x)+k*log (4/3))/log (4/3)<=T:=
   (dli t2_l).2 (by mm[t2_D,hx.h37,hx.h74,t2_j i.le (4/5:V)])
  rwa[add_div,mul_div_cancel_right₀ _ t2_l.ne'] at h1
 l m:(T:V)<=t2_w x y:=by
  l h1:(T:V)<=(log (y^ax/x)-k*log (4/3))/log (4/3):=
   (ldi t2_l).2 (by mm[t2_D,t2_x,hx.h35,hx.h37,hx.h74,t2_j i.le (4/5:V)])
  rwa[sub_div,mul_div_cancel_right₀ _ t2_l.ne'] at h1
 unfold t2_o;J mem_Icc.2 ⟨Nat.ceil_le.2 p,(nfi (by ll[t2_G T])).2 m⟩
private lemma t2_aU {x y:V} (hx:t2_k x) (hy:t2_p x y):lp (t2_b y) (λ N=>(N:V)<y*exp ((log x)^(4/5:V))\/y^ax*exp (-((log x)^(4/5:V)))<N)<=8000*((log x)^(4/5:V)/log x):=by
 set L:=log x;l k:0<L:=hx.Lp;set a:=L^(4/5:V);obtain ⟨_,_,hWge,hW1,_⟩:=t2_X hx hy;l i:0<lw (t2_b y):=by li
 set c:=y*exp a;set b:=y^ax*exp (-a);l e:y<=c:=le_mul_of_one_le_right hy.y0.le (one_le_exp (t2_j k.le _));l f:b<=y^ax:=mul_le_of_le_one_right (t2_f hy.y0 _).le (exp_le_one_iff.2 (neg_nonpos.2 (t2_j k.le _)))
 l d:1<=b:=by
  l g:exp a<=x^(1/2:V):=by rw[rdp hx.x0];J ele (by ll[hx.h41])
  calc (1:V)=exp a*exp (-a):=by rw[<-exp_add,add_neg_cancel,exp_zero]
   _<=b:=t2_n (g.trans ((t2_m hx.x1.le (by nma)).trans (hy.yl.trans hy.ya))) (exp_pos _).le
 l n:∑N∈(t2_b y).filter (λ N:U=>(N:V)<c),(N:V)⁻¹<=(1/2)*a+1:=by
  z h1:=(al1 (t2_3 hy.y1.le e)).2;rw[show log (c/y)=a by so[c,mul_div_cancel_left₀ _ hy.y0.ne',log_exp]] at h1
  calc _<=lw (logWin y c):=t2_K λ N hN=>by
        so[t2_b,logWin,mf,mi] at hN ⊢;J ⟨⟨hN.1.1.1,(nfi (hy.y0.trans_le e).le).2 hN.2.le⟩,hN.1.2⟩
   _<=_:=by li
 l m:∑N∈(t2_b y).filter (λ N:U=>b<(N:V)),(N:V)⁻¹<=(1/2)*a+1:=by
  z h1:=(al1 (t2_3 d f)).2
  rw[show log (y^ax/b)=a by
   so[b,div_mul_eq_div_div,div_self (t2_f hy.y0 _).ne',one_div,exp_neg,inv_inv,log_exp]] at h1
  calc _<=lw (logWin b (y^ax)):=t2_K λ N hN=>by
        so[t2_b,logWin,mf,mi] at hN ⊢;J ⟨⟨Nat.ceil_le.2 hN.2.le,hN.1.1.2⟩,hN.1.2⟩
   _<=_:=by li
 l j:(1/4000:V)*L<=lw (t2_b y):=by
  G:(ax-1)/4=1/4000:=by nma
  mm[hy.lyL]
 G:(1:V)<=a:=one_le_rpow hx.L1 bn
 l h:lp (t2_b y) (λ N=>(N:V)<c)+lp (t2_b y) (λ N=>b<(N:V))<=(a+2)/lw (t2_b y):=by
  unfold logProb
  ll[t2_P n i.le,t2_P m i.le,
   show ((1/2:V)*a+1)/lw (t2_b y)+((1/2)*a+1)/lw (t2_b y)=(a+2)/lw (t2_b y) by rg]
 G:2<=a:=by ds[a,L];ll[hx.h35,hx.h37,hx.h74]
 J (t2_ad _ _ _).trans <| h.trans <|
  (dld (by li:0<=2*a) (by li:a+2<=2*a) bp j).trans_eq (by rg)
private lemma t2_F {x y:V} (hx:t2_k x) (hy:t2_p x y) {n:U} (hn:n∈t2_o x y):2*t2_c x<=n/\n<=t2_a x/\t2_B x y<=n/\(n:V)<=t2_w x y:=by
 set L:=log x;l a:0<L:=hx.Lp;unfold t2_o at hn;rw[mi] at hn;G:ax-1=1/1000:=by nma
 l d:t2_B x y<=n:=(nlc _).trans (t2_r hn.1);G:(3/1000:V)*L<=log (y/x)/log (4/3):=(ldi t2_l).2 (by mm[hy.lxy,t2_D])
 l b:0<=t2_w x y:=by
  by_contra hneg;push Not at hneg
  z:=Nat.floor_eq_zero.2 (by li:t2_w x y<1);l c:n=0:=by om
  G:t2_B x y<=0:=by simpa[c] using d
  ll[t2_j a.le (4/5:V)]
 l e:(n:V)<=t2_w x y:=(t2_r hn.2).trans (nfl b)
 G:log (y^ax/x)/log (4/3)<=(1/50)*L:=(dli t2_l).2 <| by
  G:ax^3-1<=1/200:=by nma
  mm[hy.lyx,t2_x]
 J ⟨by mc (show ((2*t2_c x:U):V)<=n by pc;ll[hx.mU,t2_j a.le (4/5:V)]),
  by mc (show (n:V)<=t2_a x by ll[hx.nL,t2_j a.le (4/5:V)]),d,e⟩
private lemma t2_aA {x y:V} (hx:t2_k x) (hy:t2_p x y) {n:U} (hn:n∈t2_o x y) {N:U} (hN:N∈t2_b y) (hg:t2_g x (t2_a x) (vv (t2_a x) N)) (E:U->Prop):(pt x N=n/\E (pl x N))↔sy^[n-t2_c x] N∈t2_q x E:=by
 set L:=log x;G:0<L:=hx.Lp;set e3:=L^(3/5:V);set r:=L^(7/10:V);set b:=t2_c x;set k:=n-b;set M:=sy^[k] N;obtain ⟨h2m,g,_,_⟩:=t2_F hx hy hn;obtain ⟨⟨a,_,_⟩,_⟩:=t2_az hx hy hN hg;l d:b+k=n:=by om
 l f:k<=t2_a x:=by om
 l c:∀j,(0:V)<sy^[j] N:=t2_aj (k1 hN).2;obtain ⟨hok1,hok2⟩:=al1 (t2_E hx hy hN hg f);constructor
 . rintro ⟨hT,hE⟩
   l hTN:Nat.find a=n:=by unfold passTime at hT;simpa[a] using hT
   l i:(sy^[b] M:V)<=x:=by show (sy^[b] (sy^[k] N):V)<=x;rw[<-iaa,d];J hTN ▸ Nat.find_spec a
   l hpM:HasPass x M:=⟨b,i⟩
   l hTM:Nat.find hpM=b:=(Nat.find_eq_iff hpM).2 ⟨i,λ j hj=>by
    show ¬ (sy^[j] (sy^[k] N):V)<=x;rw[<-iaa];J Nat.find_min a bo⟩
   l hloc:pl x M=pl x N:=by
    so[passLoc,dl hpM,dl a,hTM,hTN];show sy^[b] (sy^[k] N)=sy^[n] N;rw[<-iaa,d]
   z:=(al1 (t2_E hx hy hN hg g)).1;z:=(al1 (t2_E hx hy hN hg (by om:n-1<=t2_a x))).2;z:=lg (c _) (hTN ▸ Nat.find_spec a);z:=log_lt_log hx.x0 (lt_of_not_ge (Nat.find_min a (by om:n-1<Nat.find a)));G:(k:V)+b=n:=by mc (by om:k+b=n)
   G:((n-1:U):V)+1=n:=by mc (by z:=hx.m1;om:n-1+1=n)
   unfold t2_q;rw[mf,mi]
   J ⟨⟨Nat.ceil_le.2 ((le_log_iff_exp_le (c k)).1 (show L+b*log (4/3)-r<=log M by mm[hx.h35,hx.h37,t2_D])),
    (nfi bp).2 ((log_le_iff_le_exp (c k)).1 (show log M<=L+b*log (4/3)+r by mm[hx.h35,hx.h37,t2_D]))⟩,
    t2_z (k1 hN).2 k,hpM,by simp[passTime,hpM,hTM,b],hloc.symm ▸ hE⟩
 . intro hM;obtain ⟨m,_,_,hpM,e,q⟩:=t2_W hM
   G:L+b*log (4/3)-r<=log M:=(le_log_iff_exp_le (c k)).2 m;l hTM:Nat.find hpM=b:=by unfold passTime at e;simpa[hpM] using e
   l p:∀ j ≤ k,x<(sy^[j] N:V):=λ j hj=>(log_lt_log_iff hx.x0 (c j)).1 <| by
    z:=(al1 (t2_E hx hy hN hg (hj.trans f))).1;l h:(j:V)<=k:=t2_r hj;mm[t2_x,hx.mL,hx.h35,hx.h37,hx.h74,hx.h41]
   l hTN:Nat.find a=n:=(Nat.find_eq_iff a).2 ⟨by rw[<-d,iaa];J hTM ▸ Nat.find_spec hpM,
    λ j hj=>by
     bc h: j<=k
     . ll[p j h]
     . rw[show j=(j-k)+k by om,iaa];J Nat.find_min hpM bo⟩
   l hloc:pl x N=pl x M:=by so[passLoc,dl a,dl hpM,hTN,hTM];rw[<-d,iaa]
   J ⟨by simp[passTime,a,hTN],hloc.symm ▸ q⟩
private lemma t2_aB {x:V} (hx:t2_k x):x^(99/100:V)<=t2_V x:=by
 rw[rdp hx.x0];J ele (by mm[hx.Lp,hx.h74,hx.h41,mn (t2_G (t2_c x)) t2_l.le])
private lemma t2_aa {x:V} (hx:t2_k x) {k M:U} (hkle:k<=t2_a x) {a:Fin k->U} {E:U->Prop} (hM:M∈t2_q x E):t2_e k a<=x^(-(1/2:V))*M/\x^(-(1/2:V))<=1/2/\(0:V)<M:=by
 l b:t2_V x<=M:=(t2_W hM).1;z d:=(t2_aB hx).trans b
 l c:t2_e k a<=x^(-(1/2:V))*M:=
  ((t2_T k a).trans (t2_J hkle)).trans <| (t2_O hx.x1.le).trans <|
   (t2_m hx.x1.le (by nm:(4/25:V)<=49/100)).trans <| by
    rw[show (49/100:V)=-(1/2:V)+99/100 by nm,rpow_add hx.x0];J t2_i d (t2_j hx.x0.le _)
 l e:2<=x^(1/2:V):=by mm[hx.hgm,hx.L1,t2_m hx.x1.le (by nm:(1/80:V)<=1/2)]
 J ⟨c,by rw[rpow_neg hx.x0.le,one_div];J ia bn (by simpa[one_div] using e),
  ll2 bp b⟩
private lemma t2_aC {x y:V} (hx:t2_k x) (hy:t2_p x y) {n:U} (hn:n∈t2_o x y) (E:U->Prop):(∀X:zm (3^(n-t2_c x)),3^(n-t2_c x)*∑M∈(t2_q x E).filter (λ M:U=>(M:zm (3^(n-t2_c x)))=X),(M:V)⁻¹<=4)/\0<=t2_h x E n/\t2_h x E n<=4:=by
 obtain ⟨h2m,c,_,_⟩:=t2_F hx hy hn;set b:=t2_c x;set k:=n-b
 l d:∀X:zm (3^k),3^k*∑M∈(t2_q x E).filter (λ M:U=>(M:zm (3^k))=X),(M:V)⁻¹<=4:=λ X=>
  t2_aR hx.x1 hx.m1 bo bp
   (λ M hM=>let ⟨hlo,_,h,f,h3,_⟩:=t2_W hM;⟨h,f,h3,hlo⟩)
   (by
    z h:=((pow_le_pow_right₀ (by nm:(1:V)<=3) (by om:b-1<=b)).trans (t2_at hx.x1.le)).trans
     (t2_m hx.x1.le (by nm:(1/50000:V)<=4/25+1/50000))
    z f:=t2_m hx.x1.le (by nm:(1/4:V)<=1);rw[rpow_one] at f
    ll[hx.h8,t2_j hx.x0.le ((4/25:V)+1/50000)])
   (by
    l e:(3:V)^k<=x^(4/25:V):=(t2_J (by om:k<=t2_a x)).trans (t2_O hx.x1.le)
    J (t2_i e (t2_j hx.x0.le _)).trans <|
     (by rw[<-rpow_add hx.x0];J t2_m hx.x1.le bn:_<=x^(99/100:V)).trans (t2_aB hx))
   (by
    calc 8*(3:V)^(n+b)=8*((3:V)^n*3^b):=by rw[pa]
     _<=8*(x^(4/25:V)*x^(1/50000:V)):=
          t2_i (mul_le_mul ((t2_J c).trans (t2_O hx.x1.le))
           (t2_at hx.x1.le) bp (t2_j hx.x0.le _)) bn
     _<=_:=by rw[<-rpow_add hx.x0];J hx.h8) X
 rf ⟨d,mn bp (sum_nonneg λ _ _=>mn bp (sum_nonneg λ _ _=>by po)),?_⟩
 unfold t2_h;dsimp only
 change 3^k*∑a∈t2_v x k,((2:V)^ps a k)⁻¹*
  ∑M∈(t2_q x E).filter (λ M:U=>(M:zm (3^k))=oz k k a),(M:V)⁻¹<=4
 rw[ms]
 rf (sum_le_sum (g:=λ a=>((2:V)^ps a k)⁻¹*4) λ a _=>by
  rw[mlc]
  J t2_i (d (oz k k a)) bp).trans ?_
 rw[<-sum_mul];ll[t2_aq (t2_v x k) (λ a ha=>(t2_H.1 ha).1)]
private lemma t2_Y {x y:V} (hx:t2_k x) (hy:t2_p x y) {n:U} (hn:n∈t2_o x y) {a:Fin (n-t2_c x)->U} (ha:a∈t2_v x (n-t2_c x)) {E:U->Prop} {M:U} (hM:M∈t2_q x E) (hz:(M:zm (3^(n-t2_c x)))=oz (n-t2_c x) (n-t2_c x) a):let k:=n-t2_c x;let N0:=(2^ps a k*M-t2_d k a)/3^k
  N0∈t2_b y/\sy^[k] N0=M/\vv k N0=a/\(N0:V)=(2:V)^ps a k*(M-t2_e k a)/3^k:=by
 dsimp only;set L:=log x;G:0<L:=hx.Lp;set e3:=L^(3/5:V);set F:=L^(7/10:V);set e4:=L^(4/5:V);let k:=n-t2_c x;let j:=t2_c x;obtain ⟨h2m,hnn0,q,r⟩:=t2_F hx hy hn;l B:1<=k:=by z:=hx.m1;ds[k];om
 l s:k<=t2_a x:=by ds[k];om
 obtain ⟨e,C⟩:=t2_H.1 ha;obtain ⟨d,g,c⟩:=t2_aa hx s hM;obtain ⟨w,A,i,_,_,_⟩:=t2_W hM;z t:=t2_aL hz (show t2_e k a<=M by mu[d,g,c]);obtain ⟨_,_,b⟩:=t2_ao t;let N0:=(2^ps a k*M-t2_d k a)/3^k;change (N0:V)=(2:V)^ps a k*(M-t2_e k a)/3^k at b;obtain ⟨p,h⟩:=t2_am i e t
 change sy^[k] N0=M at p;change vv k N0=a at h
 l D:N0 % 2=1:=by
  l h1:1<=v2 (3*N0+1):=by have:=e ⟨0,B⟩;rw[<-h] at this;J this
  G:2∣3*N0+1:=(Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two bo).2 h1;om
 G:L+j*log (4/3)-F<=log M:=(le_log_iff_exp_le c).2 w;G:log M<=L+j*log (4/3)+F:=(log_le_iff_le_exp c).2 A;l m:0<(M:V)-t2_e k a:=by mu[d,g,c]
 l f:(0:V)<N0:=by rw[b];po
 G:log N0=(((ps a k:U):V)-2*k)*log 2+k*log (4/3)+log (M-t2_e k a):=by
  rw[b,ld bp bp,lm bp m.ne',lpw,lpw,t2_as];rg
 G:log M-log 2<=log (M-t2_e k a):=by
  rw[<-ld c.ne' bn];J lg bp (by mu[d,g,c])
 z:=lg m (by ll[show (0:V)<=t2_e k a by po]:(M:V)-t2_e k a<=M);obtain ⟨hdev1,hdev2⟩:=abs_lt.1 (C k le_rfl);G:(k:V)+j=n:=by mc (by ds[k,j];om:k+j=n)
 z h1:=t2_n q t2_l.le;rw[add_mul,div_mul_cancel₀ _ t2_l.ne',ld hy.y0.ne' hx.x0.ne'] at h1;z I:=t2_n r t2_l.le;rw[sub_mul,div_mul_cancel₀ _ t2_l.ne',ld (t2_f hy.y0 _).ne' hx.x0.ne'] at I;l v:y<=N0:=(lli hy.y0 f).1 (by clear b;mm[t2_s,t2_C,t2_x,hx.h35,hx.h37,hx.h74])
 l u:(N0:V)<=y^ax:=(lli f (t2_f hy.y0 _)).1 (by clear b;mm[t2_s,t2_C,t2_x,hx.h35,hx.h37,hx.h74]);J ⟨by so[t2_b,logWin,mf,mi];J ⟨⟨Nat.ceil_le.2 v,(nfi (t2_f hy.y0 _).le).2 u⟩,D⟩,p,h,b⟩
private lemma t2_aV {x y:V} (hx:t2_k x) (hy:t2_p x y) (E:U->Prop):|lp (t2_b y) (λ N=>E (pl x N))-(((ax-1)/2)*log y)⁻¹*∑n∈t2_o x y,t2_h x E n|<=40000000*((log x)^(4/5:V)/log x):=by
 obtain ⟨_,q5,he,q8,_⟩:=t2_X hx hy;set L:=log x;l f:0<L:=hx.Lp;set e4:=L^(4/5:V);set W:=t2_b y;set I:=t2_o x y;set i:=((ax-1)/2)*log y;set E':=t2_q x E;set C:=lw W;set v:=C⁻¹;set r:=x^(-(1/2:V));let w:U->Prop:=λ N=>t2_g x (t2_a x) (vv (t2_a x) N);l F:0<C:=by li
 G:0<v:=inv_pos.2 F;l ht:0<=r:=t2_j hx.x0.le _;l q2:lp W (λ N=>¬ w N)<=(L^2)⁻¹:=(t2_ay hx).2 y hy
 l Y:(I.card:V)<=L:=
  (t2_r ((card_le_card (λ n hn=>by
   obtain ⟨h2m,q1,_,_⟩:=t2_F hx hy hn;z:=hx.m1;J mem_Icc.2 ⟨by om,q1⟩:I⊆Icc 1 (t2_a x))).trans
   (by rw[Nat.card_Icc];om))).trans hx.nU
 let P1:U->V:=λ n=>lp W (λ N=>sy^[n-t2_c x] N∈E'/\w N);let A:U->V:=λ n=>lp W (λ N=>sy^[n-t2_c x] N∈E'/\t2_g x (n-t2_c x) (vv (n-t2_c x) N))
 l hs1:|lp W (λ N=>E (pl x N)) - ∑n∈I,P1 n|<=(L^2)⁻¹+8000*(e4/L):=by
  l h0:lp W (λ N=>(E (pl x N)/\w N)/\pt x N∈I)=∑n∈I,P1 n:=by
   let Q N:=E (pl x N)/\w N
   l hf:lp W (λ N=>Q N/\pt x N∈I)=∑n∈I,lp W (λ N=>Q N/\pt x N=n):=by
    unfold logProb;rw[<-sum_div];congr 1
    calc _=∑N∈(W.filter Q).filter (λ N=>pt x N∈I),(N:V)⁻¹:=
          sc (by ext N;simp[and_assoc]) λ _ _=>rfl
      _=∑n∈I,∑N∈(W.filter Q).filter (λ N=>pt x N=n),(N:V)⁻¹:=
          (sum_fiberwise_eq_sum_filter _ _ _ _).symm
      _=_:=sc rfl λ _ _=>sc (by ext N;simp[and_assoc]) λ _ _=>rfl
   rw[show lp W (λ N=>(E (pl x N)/\w N)/\pt x N∈I)=∑n∈I,lp W (λ N=>Q N/\pt x N=n) from hf]
   J sc rfl λ n hn=>t2_0 λ N t=>
    ⟨λ⟨⟨a,b⟩,c⟩=>⟨(t2_aA hx hy hn t b E).1 ⟨c,a⟩,b⟩,λ⟨a,b⟩=>let ⟨c,d⟩:=(t2_aA hx hy hn t b E).2 a;⟨⟨d,b⟩,c⟩⟩
  rw[<-h0]
  rf (t2_ae (R:=λ N=>w N/\y*exp e4<=N/\(N:V)<=y^ax*exp (-e4))
   λ N t hR=>⟨λ h=>⟨⟨h,hR.1⟩,(t2_az hx hy t hR.1).2 hR.2.1 hR.2.2⟩,λ h=>h.1.1⟩).trans ?_
  let B:U->Prop:=λ N=>(N:V)<y*exp e4\/y^ax*exp (-e4)<N
  rf (t2_L (Q:=λ N=>¬ w N\/B N) λ N _ h=>by
   bc g: w N
   . right;by_contra b;ds[B] at b;push Not at b;J h ⟨g,b.1,b.2⟩
   . J Or.inl g).trans ?_
  ll[t2_ad W (λ N=>¬ w N) B,(t2_aU hx hy:lp W B<=8000*(e4/L))]
 l hs2:|∑n∈I,P1 n - ∑n∈I,A n|<=L⁻¹:=by
  rw[<-ssd]
  J ((ass _ _).trans <| t2_t λ n hn=>by
   l hkle:n-t2_c x<=t2_a x:=by z:=(t2_F hx hy hn).2.1;om
   J (t2_ae (R:=w) λ N _ hg=>
    ⟨λ h=>⟨h.1,λ j hj=>by rw[show ps (vv (n-t2_c x) N) j=ps (vv (t2_a x) N) j from t2_A hkle (vv (t2_a x) N) hj];J hg j (hj.trans hkle)⟩,
     λ h=>⟨h.1,hg⟩⟩).trans q2).trans <| (t2_n Y bp).trans_eq (by field_simp [f.ne'])
 l q9:∀n∈I,|A n-i⁻¹*t2_h x E n|<=8*r+32000000*(L^2)⁻¹:=λ n hn=>by
  obtain ⟨h2m,hnn0,_,_⟩:=t2_F hx hy hn;set k:=n-t2_c x;l hkle:k<=t2_a x:=by om
  set q:=t2_h x E n;set As:=t2_v x k;let Fa:(Fin k->U)->Fs U:=λ a=>E'.filter (λ M:U=>(M:zm (3^k))=oz k k a)
  l P:A n=v*3^k*∑a∈As,((2:V)^ps a k)⁻¹*∑M∈Fa a,((M:V)-t2_e k a)⁻¹:=by
   unfold A logProb;rw[div_eq_inv_mul,ma];congr 1;symm
   calc _=∑p∈As.sigma Fa,((3:V)^k*((2:V)^ps p.1 k)⁻¹*((p.2:V)-t2_e k p.1)⁻¹):=by
         rw[sum_sigma,ms];J sc rfl λ a _=>by rw[<-ma,ms]
    _=∑N∈W.filter (λ N=>sy^[k] N∈E'/\t2_g x k (vv k N)),(N:V)⁻¹:=by
         rf sum_bij (λ p _=>(2^ps p.1 k*p.2-t2_d k p.1)/3^k) ?_ ?_ ?_ ?_
         . rintro ⟨a,M⟩ hp;rcases mem_sigma.1 hp with ⟨ha,hM⟩;rcases k1 hM with ⟨hME,hMZ⟩
           obtain ⟨t,hs,hv,_⟩:=t2_Y hx hy hn ha hME hMZ;J k2 ⟨t,hs.symm ▸ hME,hv.symm ▸ (t2_H.1 ha).2⟩
         . rintro ⟨a1,M1⟩ h1 ⟨a2,M2⟩ h2 e
           rcases mem_sigma.1 h1 with ⟨D,hM1⟩;rcases k1 hM1 with ⟨hq,hk⟩;rcases mem_sigma.1 h2 with ⟨ha2,hM2⟩;rcases k1 hM2 with ⟨hm,hi⟩;obtain ⟨_,hs1,h6,_⟩:=t2_Y hx hy hn D hq hk;obtain ⟨_,hs2,h5,_⟩:=t2_Y hx hy hn ha2 hm hi;ds[k] at e;dsimp only at e hs1 h6 hs2 h5
           l ea:a1=a2:=by rw[<-h6,e,h5]
           l eM:M1=M2:=by rw[<-hs1,e,hs2]
           subst ea;subst eM;rfl
         . intro N t;rw[mf] at t;obtain ⟨hz,qa,_⟩:=t2_ao (t2_M k N)
           J ⟨⟨vv k N,sy^[k] N⟩,mem_sigma.2 ⟨t2_H.2 ⟨t2_ak (k1 t.1).2 k,t.2.2⟩,k2 ⟨t.2.1,hz⟩⟩,qa.symm⟩
         . rintro ⟨a,M⟩ hp;rcases mem_sigma.1 hp with ⟨ha,hM⟩;rcases k1 hM with ⟨hME,hMZ⟩
           obtain ⟨_,_,_,hR⟩:=t2_Y hx hy hn ha hME hMZ;obtain ⟨hoff,hxh,hMp⟩:=t2_aa hx hkle hME;dsimp only at hR ⊢;l hu:(M:V)-t2_e k a≠0:=by mu[hoff,hxh,hMp]
           rw[hR];field_simp [hu];rg
    _=_:=sc (by ext N;so[mf];rfl) λ _ _=>rfl
  l S:∀a∈As,∀M∈Fa a,(M:V)⁻¹<=((M:V)-t2_e k a)⁻¹/\
    ((M:V)-t2_e k a)⁻¹<=(1+2*r)*(M:V)⁻¹:=λ a _ M hM=>by
   obtain ⟨hoff,hxh,hMp⟩:=t2_aa hx hkle (k1 hM).1;set u:=(M:V)-t2_e k a;l s:0<u:=by ds[u];mu[hoff,hxh,hMp]
   rf ⟨ia s (by ll[show (0:V)<=t2_e k a by po]),?_⟩
   l hd:u⁻¹-(M:V)⁻¹=t2_e k a/(M*u):=by
    rw[eq_div_iff (mul_pos hMp s).ne',sub_mul,mlc u⁻¹,inv_mul_cancel₀ s.ne',mul_one,
       <-ma,inv_mul_cancel₀ hMp.ne',one_mul]
    ds[u];rg
   l h1:t2_e k a/(M*u)<=2*r*(M:V)⁻¹:=
    (dld bp hoff bp
      (t2_i (by ds[u];mu[hoff,hxh,hMp]) hMp.le:(M:V)*((1/2)*M)<=M*u)).trans_eq
      (by so[r];field_simp [hMp.ne'])
   rw[add_mul,one_mul];lu[hd,h1]
  l h9:v*q<=A n:=by
   rw[P];so[q,t2_h,As,Fa,E'];rw[<-ma];J t2_i (ss λ a ha=>t2_i (ss λ M hM=>(S a ha M hM).1) bp) bp
  l hb:A n<=(1+2*r)*(v*q):=by
   rw[P];so[q,t2_h,As,Fa,E']
   J (t2_i (ss λ a ha=>t2_i (ss λ M hM=>(S a ha M hM).2) bp) bp).trans_eq
    (by simp_rw[<-ms,mlc ((2:ℝ)^psum _ k)⁻¹ (1+2*r),<-ms];rg)
  obtain ⟨_,m,h4⟩:=t2_aC hx hy hn E;change 0<=q at m;change q<=4 at h4
  l q4:|A n-v*q|<=8*r:=by
   l hh:v<=1:=(inv_le_one₀ F).2 q8;l q7:v*q<=4:=by mu[hh,m,h4]
   rw[abs_le];constructor<;>mu[h9,hb,q7,ht]
  l q3:|v*q-i⁻¹*q|<=32000000*(L^2)⁻¹:=by
   l D:ax-1=1/1000:=by nma
   l h7:L<=log y:=hy.lyL;l h3:(1/4000:V)*log y<=C:=by rwa[show (ax-1)/4=(1/4000:V) by rw[D];nm] at he
   l hc:(1/4000:V)*L<=C:=by lu[h3,h7]
   l X:(1/2000:V)*L<=i:=by ds[i];rw[D];lu[h7]
   l T:0 < i:=by lu[X,f]
   rw[<-sub_mul,abs_mul,aon m,
      show v-i⁻¹=(i-C)/(C*i) by so[v];field_simp [F.ne',T.ne'],
      abs_div,aop (mul_pos F T),abs_sub_comm]
   l q6:(1/8000000:V)*L^2<=C*i:=by mu[hc,X,f]
   l h2:|C-i|/(C*i)<=8000000*(L^2)⁻¹:=
    (dld zero_le_one q5 bp q6).trans_eq (by field_simp [f.ne'])
   mu[h2,m,h4,in2 (sq_nonneg L)]
  lu[q4,q3,asl (A n) (v*q) (i⁻¹*q)]
 l hr:|∑n∈I,A n-i⁻¹*∑n∈I,t2_h x E n|<=32000001*L⁻¹:=by
  rw[ms,<-ssd];l hgm:18*L^2<=x^(1/2:V):=hx.hgm.trans (t2_m hx.x1.le bn)
  l h8:L*(8*r)<=L⁻¹:=by
   so[r];rw[rpow_neg hx.x0.le,<-ma,mli (t2_f hx.x0 _),imd,ldi f];mu[hgm,sq_nonneg L]
  l qb:L*(32000000*(L^2)⁻¹)=32000000*L⁻¹:=by field_simp [f.ne']
  J ((ass _ _).trans (t2_t q9)).trans <|
   (t2_n Y bp).trans (by lu[h8,qb,mul_add L (8*r) (32000000*(L^2)⁻¹)])
 l q0:L⁻¹<=e4/L:=by rw[<-one_div];J t2_P (one_le_rpow hx.L1 bn) f.le
 l hw:(L^2)⁻¹<=L⁻¹:=ia f (by mm[hx.L1])
 lu[hs1,hs2,hr,q0,hw,inv_pos.2 f,
  asl (lp W (λ N=>E (pl x N))) (∑n∈I,P1 n) (i⁻¹*∑n∈I,t2_h x E n),
  asl (∑n∈I,P1 n) (∑n∈I,A n) (i⁻¹*∑n∈I,t2_h x E n)]
private lemma t2_aW {x y:V} (hx:t2_k x) (hy:t2_p x y):(t2_o x y).Nonempty/\|((t2_o x y).card:V)/(((ax-1)/2)*log y)-2/log (4/3)|<=8000*((log x)^(4/5:V)/log x)/\((t2_o x y).card:V)/(((ax-1)/2)*log y)<=10:=by
 set L:=log x;l c:0<L:=hx.Lp;set a:=t2_B x y;set b:=t2_w x y;set g:=((ax-1)/2)*log y;set k:V:=((t2_o x y).card:V)
 l p:b-a=((ax-1)/log (4/3))*log y-2*L^(4/5:V):=by
  so[a,b,t2_B,t2_w,L];rw[ld (t2_f hy.y0 _).ne' hx.x0.ne',ld hy.y0.ne' hx.x0.ne',lr hy.y0];rg
 l f:ax-1=1/1000:=by nma
 l e:0<=a:=by z:=div_pos (show 0<log (y/x) by mm[hy.lxy,c]) t2_l;ll[t2_j c.le (4/5:V)]
 G:(1:V)<=L^(4/5:V):=one_le_rpow hx.L1 bn
 G:2<=b-a:=by
  l q:(3:V)<=(log (4/3))⁻¹:=(le_inv_comm₀ bn t2_l).2 (by simpa[one_div] using t2_D);rw[p,div_eq_mul_inv,f];mm[q,hx.hL,hx.h41,hy.lyL]
 l m:⌈a⌉₊<=⌊b⌋₊:=by mc (show (⌈a⌉₊:V)<=⌊b⌋₊ by ll[Nat.ceil_lt_add_one e,Nat.lt_floor_add_one b])
 l n:k=(⌊b⌋₊:V)+1 - ⌈a⌉₊:=by
  change ((Icc ⌈a⌉₊ ⌊b⌋₊).card:V)=_;rw[Nat.card_Icc,Nat.cast_sub (by om:⌈a⌉₊<=⌊b⌋₊+1),Nat.cast_add,Nat.cast_one]
 l h:|k-((ax-1)/log (4/3))*log y|<=4*L^(4/5:V):=by
  rw[n,abs_le];constructor<;>ll[nlc a,Nat.ceil_lt_add_one e,nfl (by li:0<=b),Nat.lt_floor_add_one b]
 l j:(1/2000:V)*L<=g:=by so[g,f];ll[hy.lyL]
 l i:0<g:=by ll[c]
 l d:|k/g-2/log (4/3)|<=8000*(L^(4/5:V)/L):=by
  l s:ax-1≠0:=by rw[f];nm
  l r:log y≠0:=by ll[c,hy.lyL]
  rw[show k/g-2/log (4/3)=(k-((ax-1)/log (4/3))*log y)/g by
   so[g];field_simp [s,r,t2_l.ne'],abs_div,aop i]
  J (dld bp h bp j).trans_eq (by rg)
 G:2/log (4/3)<=8:=(dli t2_l).2 (by ll[t2_x]);G:8000*(L^(4/5:V)/L)<=2:=by rw[<-mul_div_assoc,dli c];ll[hx.h41]
 J ⟨⟨⌈a⌉₊,mem_Icc.2 ⟨le_rfl,m⟩⟩,d,by ll[(al1 d).2]⟩
private lemma t2_aD {x y C14:V} (hx:t2_k x) (hC14:0<C14) (hLC:800000*C14+4<=log x) (hosc:∀n m:U,1<=m->m<=n->osc m n<=C14*(m:V)^(-1:V)) (hy:t2_p x y) {n:U} (hn:n∈t2_o x y) (E:U->Prop):|t2_h x E n-t2_N x E|<=(800000*C14+4)*(log x)⁻¹/\|t2_N x E|<=5:=by
 set L:=log x;l q:0<L:=hx.Lp;obtain ⟨h2m,hnn0,_,_⟩:=t2_F hx hy hn;obtain ⟨e,w,hS4⟩:=t2_aC hx hy hn E;set c:=t2_c x;set k:=n-c;l p:c<=k:=by om
 l d:k<=t2_a x:=by om
 set C:=t2_q x E;set t:=t2_v x k;set Z:=t2_N x E;set D:=800000*C14+4;let r:zm (3^k)->V:=λ X=>3^k*∑M∈C.filter (λ M:U=>(M:zm (3^k))=X),(M:V)⁻¹;l b:∀X,0<=r X:=λ _=>mn bp (sum_nonneg λ _ _=>by po);let f a:=r (oz k k a);let f1 a:=if a∈t then f a else 0;let f2 a:=if a∉t then f a else 0
 l A:t2_h x E n=H k f1:=by
  rw[t2_aG];unfold t2_h;dsimp only;rw[ms];J sc rfl λ a ha=>by rw[t2_aK (t2_H.1 ha).1];so[f,r,C];rg
 G:|t2_h x E n-H k f|<=2*(L^2)⁻¹:=by
  l v:∀(P:(Fin k->U)->Prop) [DecidablePred P],∃B,∀a,|if P a then f a else 0|<=B:=λ P _=>⟨4,λ a=>by
   si
   . rw[aon (b _)];J e _
   . rw[abs_zero];nm⟩
  l F:H k f=H k f1+H k f2:=by
   rw[<-E_geom2_add (v (·∈t)) (v (·∉t))];congr 1;ext a;bc h: a∈t<;>simp[h]
  l u:0<=H k f2:=E_geom2_nonneg λ a=>by
   bc h: a∈t<;>simp[f2,f,h,b]
  G:H k f2<=4*H (t2_a x) (λ a=>if ¬ t2_g x (t2_a x) a then 1 else 0):=by
   let s:(Fin k->U)->V:=λ a=>if ¬ t2_g x k a then 1 else 0
   calc _=H k (λ a=>if ¬ t2_g x k a then f a else 0):=t2_ah k λ a hp=>by
         l h1:a∈t↔t2_g x k a:=by so[t,t2_H];J ⟨And.right,λ h=>⟨hp,h⟩⟩
         so[f2,h1]
    _<=H k (λ a=>(4:V)*s a):=
         E_geom2_mono
          (λ a=>by bc h: t2_g x k a<;>simp[f,h,b])
          (λ a=>by
           ds[s]
           bc h: t2_g x k a
           . simp[h]
           . simp[h,f];ll[e (oz k k a)])
          ⟨4,λ _=>by ds[s];si<;>nm⟩
    _=4*H k s:=E_geom2_smul 4 s
    _=4*H (t2_a x) (λ a=>s (λ i:Fin k=>a ⟨i.1,ll2 i.2 d⟩)):=by rw[t2_Q d]
    _<=_:=by
         rf t2_i (E_geom2_mono (λ _=>by ds[s];si<;>nm) (λ a=>?_)
          ⟨1,λ _=>by si<;>nm⟩) bn
         ds[s]
         bc h1: t2_g x k (λ i:Fin k=>a ⟨i.1,ll2 i.2 d⟩)
         . simp[h1];si<;>nm
         . l h2:¬ t2_g x (t2_a x) a:=λ h=>h1 λ j hj=>by rw[t2_A d a hj];J h j (hj.trans d)
           simp[h1,h2]
  G:4*(2*L^2)⁻¹=2*(L^2)⁻¹:=by field_simp [q.ne'];rg
  rw[A,F,show H k f1-(H k f1+H k f2)=-H k f2 by rg,abs_neg,aon u];ll[(t2_ay hx).1]
 l R:H k f=∑X:zm (3^k),r X*sp k X:=by
  rw[<-t2_aI k _ ⟨4,λ a=>by rw[aon (b _)];J e _⟩];so[f];simp_rw[t2_aN]
  simp_rw[show ∀a:Fin k->ℕ,r (offsetRevZMod k k a)=∑X:ZMod (3^k),r X*(if offsetRevZMod k k a=X then (1:ℝ) else 0)
   from λ _=>by so[mul_ite,mul_one,mul_zero,sum_ite_eq,mu0,↓reduceIte]]
  rw[t2_4 k univ _ 4 λ X _ a=>by
   si
   . rw[mul_one,aon (b X)];J e X
   . rw[mul_zero,abs_zero];nm]
  J sc rfl λ X _=>by rw[E_geom2_smul];rfl
 let φ:=ZMod.castHom (pow_dvd_pow 3 p) (zm (3^c));let avg X:=((3:V)^(k-c))⁻¹*sp c (φ X)
 l I:∑X:zm (3^k),r X*avg X=Z:=by
  l S:(3:V)^k*((3:V)^(k-c))⁻¹=3^c:=by
   rw[show (3:V)^k=3^c*3^(k-c) by rw[<-pa,Nat.add_sub_cancel' p]];J mul_inv_cancel_right₀ bp _
  calc _=3^c*∑X:zm (3^k),∑M∈C.filter (λ M:U=>(M:zm (3^k))=X),sp c (M:zm (3^c))*(M:V)⁻¹:=by
        rw[<-S,ms];rf sc rfl λ X _=>?_;so[r,avg,ms,sum_mul];J sc rfl λ M hM=>by rw[<-(k1 hM).2,map_natCast];rg
   _=Z:=by
        so[Z,t2_N,C];congr 1;J sum_fiberwise_of_maps_to (g:=λ M:U=>(M:zm (3^k))) (λ _ _=>mu0 _) _
 G:|H k f-Z|<=800000*C14*L⁻¹:=by
  l h1:|H k f-Z|<=4*osc c k:=by
   rw[R,<-I,<-ssd]
   calc _<=∑X:zm (3^k),|r X*sp k X-r X*avg X|:=ass _ _
    _<=∑X:zm (3^k),4*|sp k X-avg X|:=ss λ X _=>by
         rw[<-mul_sub,abs_mul,aon (b X)];J t2_n (e X) (abs_nonneg _)
    _=_:=by
         rw[<-ms];congr 1;unfold osc;rw[dl p];J sc rfl λ X _=>by ds[avg,φ];rw[t2_aO p]
  l h2:(c:V)⁻¹<=200000*L⁻¹:=by
   rw[<-one_div,<-div_eq_mul_inv,div_le_div_iff₀ (ncp hx.m1) q];ll[hx.mL]
  G:osc c k<=C14*(c:V)⁻¹:=by simpa[rpow_neg_one] using hosc k c hx.m1 p
  mm[hC14]
 l Q:|t2_h x E n-Z|<=D*L⁻¹:=by
  rw[show D*L⁻¹=800000*C14*L⁻¹+4*L⁻¹ by so[D];rg];ll[asl (t2_h x E n) (H k f) Z,ia q (by mm[hx.L1]:L<=L^2),inv_pos.2 q]
 l N:|Z|<=5:=by
  G:D*L⁻¹<=1:=by rw[mli q];li
  z h2:=asl Z (t2_h x E n) 0;rw[sub_zero,sub_zero,abs_sub_comm,aon w] at h2;li
 J ⟨Q,N⟩
theorem prop_1_11 :
  ∃ C:ℝ,0 < C∧∃ c:ℝ,0 < c∧∀ᶠ x:ℝ in Filter.atTop,
   logProb (logWin (x^alpha) (x^(alpha^2))) (fun N=>¬ HasPass x N) ≤ C*x^(-c)∧
   logProb (logWin (x^(alpha^2)) (x^(alpha^3))) (fun N=>¬ HasPass x N) ≤ C*x^(-c)∧
   ∀ E:ℕ → Prop,
    |logProb (logWin (x^alpha) (x^(alpha^2))) (fun N=>E (passLoc x N)) -
     logProb (logWin (x^(alpha^2)) (x^(alpha^3))) (fun N=>E (passLoc x N))|
      ≤ C*(Real.log x)^(-c):=by
 obtain ⟨S,k,h⟩:=prop_1_14 1 zero_lt_one;let D:V:=800000*S+4;let r:V:=40000000+10*D+40000;let C:V:=max 11 (2*r);let c:V:=1/25600;l j:0<=D:=by ds[D];po
 rf ⟨C,ll2 (by nm:(0:V)<11) (le_max_left _ _),c,by nm,?_⟩
 filter_upwards [t2_aT,tendsto_log_atTop.eventually (eventually_ge_atTop D)] with x hx hLC
 set L:=log x;l e:0<L:=hx.Lp;set q:=2/log (4/3);l g:(x^ax)^ax=x^(ax^2):=by rw[<-rm hx.x0.le,<-sq]
 l f:(x^(ax^2))^ax=x^(ax^3):=by rw[<-rm hx.x0.le];congr 1
 l b:x^ax<=x^(ax^2):=t2_m hx.x1.le (by nma);z A:=t2_aw hx le_rfl b;z w:=t2_aw hx b le_rfl
 rf ⟨by rw[<-g];J (t2_ax hx A).trans (t2_n (le_max_left _ _) (t2_j hx.x0.le _)),
  by rw[<-f];J (t2_ax hx w).trans (t2_n (le_max_left _ _) (t2_j hx.x0.le _)),λ E=>?_⟩
 l F:L^(4/5:V)/L<=L^(-c):=by
  rw[show L^(4/5:V)/L=L^(-(1/5:V)) by rw[<-rpow_sub_one e.ne'];congr 1;nm];J t2_m hx.L1 (by ds[c];nm)
 l B:L⁻¹<=L^(-c):=by rw[<-rpow_neg_one];J t2_m hx.L1 (by ds[c];nm)
 set Z:=t2_N x E
 l d:∀y,t2_p x y->|lp (t2_b y) (λ N=>E (pl x N))-q*Z|<=r*L^(-c):=λ y hy=>by
  obtain ⟨⟨nw,Q⟩,hre,hr10⟩:=t2_aW hx hy;l R:|Z|<=5:=(t2_aD hx k hLC h hy Q E).2;set I:=t2_o x y;set a:=((ax-1)/2)*log y;l i:0<a:=mul_pos (by nma) (e.trans_le hy.lyL);l s:|(I.card:V)/a-q|<=8000*(L^(4/5:V)/L):=hre;l m:(I.card:V)/a<=10:=hr10
  l v:|lp (t2_b y) (λ N=>E (pl x N))-a⁻¹*∑n∈I,t2_h x E n|<=40000000*(L^(4/5:V)/L):=t2_aV hx hy E
  l P:|a⁻¹*∑n∈I,t2_h x E n-(I.card/a)*Z|<=10*D*L⁻¹:=by
   rw[show a⁻¹*∑n∈I,t2_h x E n-(I.card/a)*Z=a⁻¹*∑n∈I,(t2_h x E n-Z) by
       rw[ssd,sum_const,nsmul_eq_mul];rg,abs_mul,aop (inv_pos.2 i)]
   l Y:a⁻¹*|∑n∈I,(t2_h x E n-Z)|<=a⁻¹*(I.card*(D*L⁻¹)):=
    t2_i ((ass _ _).trans (t2_t λ n hn=>(t2_aD hx k hLC h hy hn E).1)) (in2 i.le)
   rw[show a⁻¹*(I.card*(D*L⁻¹))=(I.card/a)*(D*L⁻¹) by rg] at Y;mm[t2_n m (mn j (in2 e.le))]
  l M:|(I.card/a)*Z-q*Z|<=40000*(L^(4/5:V)/L):=by
   rw[<-sub_mul,abs_mul];J (mul_le_mul s R (abs_nonneg _) bp).trans_eq (by rg)
  l p:40000000*(L^(4/5:V)/L)+10*D*L⁻¹+40000*(L^(4/5:V)/L)<=r*L^(-c):=by
   ds[r];mm[j,F,B]
  ll[v,P,M,p,
   asl (lp (t2_b y) (λ N=>E (pl x N))) (a⁻¹*∑n∈I,t2_h x E n) (q*Z),
   asl (a⁻¹*∑n∈I,t2_h x E n) ((I.card/a)*Z) (q*Z)]
 z u:=d (x^ax) A;ds[t2_b] at u;rw[g] at u;z t:=d (x^(ax^2)) w;ds[t2_b] at t;rw[f] at t;set W:=lp (logWin (x^ax) (x^(ax^2))) (λ N=>E (pl x N));set T:=lp (logWin (x^(ax^2)) (x^(ax^3))) (λ N=>E (pl x N));z X:=asl W (q*Z) T;rw[abs_sub_comm (q*Z)] at X;G:2*r<=C:=le_max_right 11 (2*r)
 mm[t2_j e.le (-c)]
end
end
end Collatz.P.S0019Aux
namespace Collatz.P.S0019Aux
noncomputable section
open Real Finset Classical
open Nat (find find_spec le_ceil)
local notation "Z"=>ℝ
local macro "j2":term=>`(fun _ _=>(by positivity))
local macro "j3":term=>`(fun _ _ _=>(by positivity))
local macro "bp":term=>`((by positivity))
local macro "bo":term=>`((by omega))
local macro "bl":term=>`((by linarith))
local macro "bn":term=>`((by norm_num))
local macro "w":tactic=>`(tactic|omega)
local macro "d":tactic=>`(tactic|linarith)
local macro "p" "[" xs:term,* "]":tactic=>`(tactic|linarith [$xs,*])
local macro "na":tactic=>`(tactic|norm_num [alpha])
local macro "mc" t:term : tactic=>`(tactic|exact_mod_cast $t)
local macro "e" t:term : tactic=>`(tactic|exact $t)
local macro "bc" h:ident ":" p:term : tactic=>`(tactic|by_cases $h:ident : $p)
local macro "l" h:ident ":" t:term ":=" v:term : tactic=>`(tactic|have $h:ident : $t := $v)
local macro "o" h:ident ":=" v:term : tactic=>`(tactic|have $h:ident := $v)
local macro "o" ":=" v:term : tactic=>`(tactic|have := $v)
local notation "V"=>alpha
local notation "D"=>logWeight
local notation "Y"=>HasPass
local notation "G"=>logWin
local notation "O"=>range
local notation "J"=>logProb
local notation "v"=>mem_filter.mp
local notation "f2"=>mem_filter.mpr
local notation "i2"=>mem_Icc.mpr
local notation "ul"=>mem_union_left
local notation "ur"=>mem_union_right
local notation "ml"=>mul_le_mul_of_nonneg_left
local notation "mr"=>mul_le_mul_of_nonneg_right
local notation "sl"=>sum_le_sum_of_subset_of_nonneg
local notation "sn"=>sum_nonneg
local notation "ia"=>Function.iterate_add_apply
local notation "ib"=>Function.iterate_succ_apply
local notation "op"=>Nat.ordProj_mul_ordCompl_eq_self
local notation "dl"=>div_le_iff₀
local notation "lm"=>le_max_left
local notation "rm"=>le_max_right
local notation "rp"=>rpow_pos_of_pos
local notation "ll"=>log_le_log
private lemma t1_r {α} [DecidableEq α] {s t:Finset α} {f:α->Z} (hf:∀x,0<=f x):∑x∈s ∪ t,f x<=∑x∈s,f x+∑x∈t,f x:=by p[sum_union_inter (s₁:=s) (s₂:=t) (f:=f),sn λ x (_:x∈s ∩ t)=>hf x]
private lemma t1_U {ι α} [DecidableEq α] {I:Finset ι} {g:ι->Finset α} {f:α->Z} (hf:∀x,0<=f x):∑x∈I.biUnion g,f x<=∑i∈I,∑x∈g i,f x:=by induction I using Finset.induction_on with | empty=>simp | insert a s ha ih=>rw[biUnion_insert,sum_insert ha];e (t1_r hf).trans bl
private lemma t1_5:∀(a m:ℕ),T^[a] (2^a*m)=m | 0,_=>by simp | a+1,m=>by rw[ib,pow_succ',mul_assoc,show T (2*(2^a*m))=2^a*m by unfold T;simp only[show (2*(2^a*m)) % 2=0 by w,ite_true];w];e t1_5 a m
private lemma t1_J:∀(m N:ℕ),N % 2=1->∃k,T^[k] N=syr^[m] N
 | 0,_,_=>⟨0,rfl⟩
 | m+1,N,ho=>by obtain ⟨k1,hk1⟩:=t1_J m N ho;set M:=syr^[m] N;o mo:=t1_A ho m;l hf:2^v2 (3*M+1)*syr M=3*M+1:=op _ 2;cases ha:v2 (3*M+1) with | zero=>rw[ha,pow_zero,one_mul] at hf;o:=t1_1 M;w | succ a'=>l h1:T^[a'+1] M=syr M:=(by rw[ib];unfold T;simp only[show M % 2≠0 by w,ite_false];rw[show (3*M+1)/2=2^a'*syr M by rw[<-hf,ha,pow_succ',mul_assoc,Nat.mul_div_right _ bo]];e t1_5 a' (syr M));e ⟨a'+1+k1,by rw[ia,hk1,h1,Function.iterate_succ_apply']⟩
private lemma t1_K {a b:Z} (ha:1<=a) (ab:a<=b):D (G a b)<=1+log b-log a:=by
 unfold logWeight logWin;set m:=⌈a⌉₊;set q:=⌊b⌋₊;bc h:m<=q
 . l hc:1<=m:=Nat.ceil_pos.mpr bl;o hs:=sum_Ico_consecutive (λ n:ℕ=>(n:Z)⁻¹) hc (bo:m<=q+1);rw[show Ico 1 m=Icc 1 (m-1) by rw[<-Ico_add_one_right_eq_Icc,(bo:m-1+1=m)],Ico_add_one_right_eq_Icc,Ico_add_one_right_eq_Icc] at hs;l h1:∑n∈(Icc m q).filter (· % 2=1),(n:Z)⁻¹<=∑n∈Icc m q,(n:Z)⁻¹:=sl (filter_subset _ (Icc m q)) j3;o h2:=harmonic_floor_le_one_add_log b (ha.trans ab);o h3:=(ll bl (le_ceil a)).trans (by simpa[show m-1+1=m by w] using log_add_one_le_harmonic (m-1));simp only[harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h2 h3;d
 . rw[Icc_eq_empty bo,filter_empty,sum_empty];o:=ll bl ab;d
private lemma t1_V:Collatz.S.S0019:=by
 rcases prop_1_11 with ⟨c0,hc0,c,hc,hv⟩;rcases Filter.eventually_atTop.mp hv with ⟨x0,hx0⟩;l a1:1<V:=(by na);l a2:0<V:=(by na);set q:=V^(-c);l hq:q<1:=rpow_lt_one_of_one_lt_of_neg a1 bl;l q0:0<=q:=rpow_nonneg a2.le _;l q1:0<1-q:=bl;l hr:∀{a b:Z},1<=a->1<=b->a<=a^b:=λ ha hb=>(rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_le ha hb);set K0:=1/(1-q);set c1:=c0*(1+2*K0);l hc1:0<c1:=bp;set c2:=2*V*c1;l hc2:0<c2:=bp;intro f hf z hz
 obtain ⟨A,A0⟩:=pow_unbounded_of_one_lt (4/z) (bn:(1:Z)<2);l hA:((2:Z)^A)⁻¹<=z/4:=(by rw[<-one_div];e (dl bp).mpr (by p[(div_lt_iff₀ hz).mp A0]));set L:=max (max 1000 (log (max 1 x0))) ((8*c2/z)^c⁻¹);set y:=exp L;set g0:=L^(-c);l hL:1000<=L:=(lm _ _).trans (lm _ _);l lp:0<L:=bl;l hly:log y=L:=log_exp L;l y0:1000<=y:=(by p[add_one_le_exp L]);l yp:0<y:=bl;l g1:0<=g0:=rpow_nonneg lp.le _;l yx:x0<=y:=(rm 1 x0).trans ((exp_log (lt_of_lt_of_le bn (lm 1 x0))).symm.le.trans (exp_le_exp.mpr ((rm _ _).trans (lm _ _))));l y2:2*c2*g0<=z/4:=(by l lc:8*c2/z<=L^c:=(by simpa[rpow_inv_rpow (bp:0<=8*c2/z) hc.ne'] using rpow_le_rpow (bp:0<=(8*c2/z)^c⁻¹) (rm _ _) hc.le);dsimp[g0];rw[rpow_neg lp.le,mul_inv_le_iff₀ (rp lp c)];p[(dl hz).mp lc])
 obtain ⟨y1,yf⟩:=hf (y+1);let H (k:ℕ):Z:=∑n∈Icc 1 k,(n:Z)⁻¹;set b0:Z:=H y1+2*(2*L+3);set R:=max (y^V) (exp (2*b0/z));set X:=⌈R⌉₊;l xa:y^V<=X:=(lm _ _).trans (le_ceil R);l xb:b0<=(z/2)*log X:=(by o h:=ll (exp_pos _) ((rm _ _).trans (le_ceil R));rw[log_exp] at h;p[(dl hz).mp h])
 refine ⟨max X 2,λ x hx=>?_⟩;o xx:=(lm _ _).trans hx;o x2:=(rm _ _).trans hx;l xn:y^V<=x:=xa.trans (by mc xx);let w1:=D ((G 1 x).filter λ m=>¬Y y m)
 l hg:w1<=c2*g0*log x+2*L+3:=(by
  let Yp k:=y^(V^k);let W k:=G (Yp (k+1)) (Yp (k+2));let B N:=¬Y y N;let Q k N:=¬Y y (passLoc (Yp k) N);l yg:∀k,y<=Yp k:=λ k=>hr bl (one_le_pow₀ a1.le);l yu:∀k,x0<=Yp k:=λ k=>yx.trans (yg k);l ly:∀r,log (y^r)=r*L:=λ r=>(by rw[log_rpow yp,hly]);l yw:∀k m,(Yp k)^(V^m)=Yp (k+m):=λ k m=>(by simp[Yp,<-rpow_mul yp.le,<-pow_add]);l yp1:∀k,(Yp k)^V=Yp (k+1):=λ k=>(by simpa using yw k 1);l yl:∀k,(log (Yp k))^(-c)=g0*q^k:=λ k=>(by simp only[Yp,g0,q,ly];rw[mul_rpow bp lp.le,mul_comm,<-rpow_natCast V,<-rpow_mul a2.le,mul_comm (k:Z),rpow_mul a2.le,rpow_natCast]);l lu:∀k,(Yp k)^(-c)<=(log (Yp k))^(-c):=λ k=>rpow_le_rpow_of_nonpos (log_pos (by p[yg k])) (by p[log_le_sub_one_of_pos (by p[yg k] : 0<Yp k)]) bl
  l sp:∀S (P:ℕ->Prop) k,(∀N,Y (Yp k) N->Y y (passLoc (Yp k) N)->¬P N)->J S P<=J S (λ N=>¬Y (Yp k) N)+J S (Q k):=λ S P k h=>(t1_l λ N _ hp=>if hu:Y (Yp k) N then Or.inr (λ hq=>h N hu hq hp) else Or.inl hu).trans (by unfold logProb;rw[<-add_div];refine div_le_div_of_nonneg_right ((sl ?_ j3).trans (t1_r λ _=>bp)) (sn j2);intro N hN;simp only[mem_union,mem_filter] at hN ⊢;tauto)
  l tl:∀k,J (W k) (Q k)<=2*c0*g0*K0*(1-q^k):=λ k=>by
   induction k with
   | zero=>rw[pow_zero,sub_self,mul_zero];unfold logProb;rw[sum_eq_zero λ N hN=>by simp only[mem_filter] at hN;e absurd ⟨0,by dsimp[Yp];rw[pow_zero,rpow_one];bc h:Y y N<;>[simpa[passLoc,h] using find_spec h;simpa[passLoc,h] using (by d:(1:Z)<=y)]⟩ hN.2,zero_div]
   | succ k ih=>o h1:=hx0 (Yp k) (yu k);rw[yp1 k,yw k 2,yw k 3] at h1;l ua:Yp k<=Yp (k+1):=(by rw[<-yp1 k];e hr (by p[yg k]) a1.le);o h2:=sp (W (k+1)) (Q (k+1)) k λ N hu hq hQ=>hQ (by l hy:Y (Yp (k+1)) N:=let ⟨j,hj⟩:=hu;⟨j,hj.trans ua⟩;simp only[passLoc,hu,hy,↓reduceDIte] at hq ⊢;let ⟨j,hj⟩:=hq;e ⟨j+(find hu-find hy),by rw[<-ia,add_assoc,Nat.sub_add_cancel (Nat.find_min' hy ((find_spec hu).trans ua)),ia];e hj⟩);o h3:=(abs_le.mp (h1.2.2 B)).1;o h4:=ml (lu k) hc0.le;rw[yl k] at h3 h4;have:2*c0*g0*K0*(1-q^k)+2*(c0*(g0*q^k))=2*c0*g0*K0*(1-q^(k+1)):=(by dsimp[K0];rw[pow_succ];field_simp[(bl:1-q≠0)];ring);dsimp[W,Q,B] at ih h2 h3 ⊢;p[h1.2.1]
  l lc:∀k,J (W k) B<=c1*g0:=λ k=>(by o h1:=hx0 (Yp k) (yu k);rw[yp1 k,yw k 2] at h1;o h2:=sp (W k) B k λ N hu hq hB=>hB (by simp only[passLoc,hu,↓reduceDIte] at hq;let ⟨j,hj⟩:=hq;e ⟨j+find hu,by rw[ia];e hj⟩);o h3:=mul_le_of_le_one_right (bp:0<=2*c0*g0*K0) (by p[pow_nonneg q0 k] : 1-q^k<=1);o h4:=ml ((lu k).trans (rpow_le_rpow_of_nonpos lp (hly ▸ ll yp (yg k)) bl)) hc0.le;rw[show c1*g0=c0*g0+2*c0*g0*K0 by dsimp[c1];ring];dsimp[W] at h2 ⊢;p[h1.1,tl k])
  l ek:∃K:ℕ,(x:Z)<=Yp (K+1):=(by obtain ⟨K,hK⟩:=pow_unbounded_of_one_lt (log x/L) a1;e ⟨K,by rw[<-log_le_log_iff (by p[rp yp V]) (rp yp _),ly];e ((dl lp).mp hK.le).trans (mr (pow_le_pow_right₀ a1.le (Nat.le_succ K)) lp.le)⟩);set K:=find ek;o kl:=find_spec ek;l kp:Yp K<=x:=(by cases h:K with | zero=>simp[Yp];p[hr (bl:1<=y) a1.le] | succ K'=>o:=Nat.find_min ek (bo:K'<K);d)
  l sc0:w1<=D (G 1 (Yp 1))+∑k∈O K,D ((W k).filter B):=(by
   l fl:∀k (n:ℕ),(n:Z)<=Yp k->n<=⌊Yp k⌋₊:=λ _ _ h=>(Nat.le_floor_iff (rpow_nonneg yp.le _)).mpr h;l sb:(G 1 x).filter B ⊆ G 1 (Yp 1) ∪ (O K).biUnion λ k=>(W k).filter B:=λ N hN=>(by
    rcases v hN with ⟨no,hB⟩;rcases v no with ⟨hI,ho⟩;rcases mem_Icc.mp hI with ⟨h1,h2⟩;bc hle:(N:Z)<=Yp 1
    . e ul _ (f2 ⟨i2 ⟨h1,fl 1 N hle⟩,ho⟩)
    . l nx:(N:Z)<=Yp (K+1):=(by rw[Nat.floor_natCast] at h2;e (Nat.cast_le.mpr h2).trans kl);l k1:1<=K:=(by cases hK:K with | zero=>rw[hK] at nx;d | succ _=>w);l k2:(N:Z)<=Yp (K-1+2):=(by rwa[show K-1+2=K+1 by w]);l ex:∃k,(N:Z)<=Yp (k+2):=⟨K-1,k2⟩;set j:=find ex;l hj:Yp (j+1)<=(N:Z):=(by cases j0:j with | zero=>d | succ j'=>o:=Nat.find_min ex (bo:j'<j);rw[show j'+1+1=j'+2 by w];d);e ur _ (mem_biUnion.mpr ⟨j,mem_range.mpr (by o:=Nat.find_min' ex k2;w),f2 ⟨f2 ⟨i2 ⟨Nat.ceil_le.mpr hj,fl _ N (find_spec ex)⟩,ho⟩,hB⟩⟩));unfold logWeight;e ((sl sb j3).trans (t1_r λ _=>bp)).trans (add_le_add le_rfl (t1_U λ _=>bp)))
  l hd:D (G 1 (Yp 1))<=2*L+3:=(by o h1:=t1_K le_rfl ((bl:(1:Z)<=y).trans (yg 1));rw[log_one,ly] at h1;p[h1,mr (by na:V<=2) lp.le]);l bk:∀k∈O K,D ((W k).filter B)<=(2*c1*g0*(V-1)*L)*V^(k+1):=λ k _=>(by
   l hm:D ((W k).filter B)<=c1*g0*D (W k):=(by
    bc h0:D (W k)=0
    . e (sl (filter_subset B (W k)) j3).trans_eq (by unfold logWeight at h0 ⊢;rw[h0,mul_zero])
    . e (dl (lt_of_le_of_ne (sn j2) (Ne.symm h0))).mp (by convert lc k using 1;unfold logWeight logProb;congr 2;ext N;simp));l tt:D (W k)<=2*(V-1)*(V^(k+1)*L):=(by o hw:=t1_K (a:=Yp (k+1)) (b:=Yp (k+2)) (by p[yg (k+1)]) (by rw[<-yp1 (k+1)];e hr (by p[yg (k+1)]) a1.le);rw[ly,ly,pow_succ' V (k+1),mul_assoc V] at hw;set M:=V^(k+1)*L;l h1:1000<=M:=hL.trans (le_mul_of_one_le_left lp.le (one_le_pow₀ a1.le));e hw.trans (by l hv:V-1=1/1000:=(by na);l h2:1<=(V-1)*M:=(by rw[hv];d);p[show V*M-M=(V-1)*M by ring,show 2*(V-1)*M=2*((V-1)*M) by ring]));e (hm.trans (ml tt bp)).trans_eq (by ring))
  set S0:=∑k∈O K,V^(k+1);l hs:(V-1)*S0<=V*V^K:=(by dsimp[S0];induction K with | zero=>simp;d | succ k ih=>rw[sum_range_succ,mul_add];rw[<-pow_succ' V k] at ih;p[show (V-1)*V^(k+1)+V^(k+1)=V*V^(k+1) by ring]);l lx:V^K*L<=log x:=(by o h:=ll (rp yp _) kp;rwa[ly] at h);l bs:∑k∈O K,D ((W k).filter B)<=c2*g0*log x:=((sum_le_sum bk).trans_eq (by rw[<-mul_sum])).trans (by rw[show 2*c1*g0*(V-1)*L*S0=(2*c1*g0)*(((V-1)*S0)*L) by ring,show c2*g0*log x=(2*c1*g0)*(V*log x) by dsimp[c2];ring];e ml ((mr hs lp.le).trans ((by ring:V*V^K*L=V*(V^K*L)).trans_le (ml lx a2.le))) bp);d)
 l hh:log x<=H x:=(by simpa[H,harmonic_eq_sum_Icc,Nat.floor_natCast] using log_le_harmonic_floor x bp);l im:∀(a:ℕ) (I:Finset ℕ),∑n∈I.image (λ m:ℕ=>2^a*m),(n:Z)⁻¹=((2:Z)^a)⁻¹*∑m∈I,(m:Z)⁻¹:=λ a I=>(by rw[sum_image (λ _ _ _ _ h=>Nat.eq_of_mul_eq_mul_left bp h),mul_sum];e sum_congr rfl λ _ _=>by push_cast;rw[mul_inv])
 l sp:(∑n∈Icc 1 x,if (∀k,f n<=((T^[k] n:ℕ):Z)) then (1:Z)/n else 0)<=H y1+((2:Z)^A)⁻¹*H x+∑a∈O A,((2:Z)^a)⁻¹*w1:=(by
  set E:=(Icc 1 x).filter λ n=>∀k,f n<=((T^[k] n:ℕ):Z);rw[<-sum_filter,add_assoc];simp_rw[one_div];set S1:=Icc 1 y1;set S2:=(Icc 1 x).image (2^A*·);set S3:=(O A).biUnion λ a=>((G 1 x).filter λ m=>¬Y y m).image (2^a*·)
  l sb:E ⊆ S1 ∪ (S2 ∪ S3):=λ n hn=>(by
   rcases v hn with ⟨hI,fn⟩;rcases mem_Icc.mp hI with ⟨n1,nx⟩;bc hs:n<=y1
   . e ul _ (i2 ⟨n1,hs⟩)
   . refine ur _ ?_;bc hd:2^A ∣ n
     . rcases hd with ⟨q,hq⟩;e ul _ (mem_image.mpr ⟨q,i2 ⟨by cases q with | zero=>simp at hq;w | succ _=>w,by o:=Nat.le_mul_of_pos_left q (Nat.one_le_pow A 2 bo);w⟩,hq.symm⟩)
     . refine ur _ (mem_biUnion.mpr ?_);set a:=n.factorization 2;set m:=n/2^a;l f0:2^a*m=n:=op n 2;l aa:a<A:=by_contra λ h=>hd (dvd_trans (pow_dvd_pow 2 (not_lt.mp h)) ⟨m,f0.symm⟩);l mo:m % 2=1:=(by have:¬2 ∣ m:=Nat.not_dvd_ordCompl Nat.prime_two (bo:n≠0);w);l m0:¬Y y m:=λ⟨j,hj⟩=>(by obtain ⟨k,hk⟩:=t1_J j m mo;o h1:=fn (k+a);rw[ia,<-f0,t1_5 a m,hk,f0] at h1;p[yf n bo]);e ⟨a,mem_range.mpr aa,mem_image.mpr ⟨m,f2 ⟨f2 ⟨i2 ⟨by simp;e Nat.pos_of_ne_zero λ h=>by simp[h] at mo,by rw[Nat.floor_natCast];e (Nat.div_le_self n _).trans nx⟩,mo⟩,m0⟩,f0⟩⟩)
  e (sl sb j3).trans ((t1_r λ _=>bp).trans (add_le_add le_rfl ((t1_r λ _=>bp).trans (add_le_add (im A _).le ((t1_U λ _=>bp).trans_eq (sum_congr rfl λ a _=>im a _)))))))
 l s4:∑a∈O A,((2:Z)^a)⁻¹<=2:=(by simp_rw[<-inv_pow];rw[geom_sum_eq bn,<-sub_nonneg,show 2-(((2:Z)⁻¹)^A-1)/(2⁻¹-1)=2*((2:Z)⁻¹)^A by ring];e bp);l t3:∑a∈O A,((2:Z)^a)⁻¹*w1<=2*(c2*g0*log x+2*L+3):=(by rw[<-sum_mul];e (mr s4 (sn j2 : 0<=w1)).trans (ml hg bn));l b1:b0<=(z/2)*log x:=xb.trans (ml (ll (by p[rp yp V]) (by mc xx)) bp);dsimp[b0] at b1;simp_rw[one_div] at sp ⊢;change _<=z*H x;p[mr hA (sn j2 : 0<=H x),mr y2 (log_nonneg (by mc (bo:1<=x) : (1:Z)<=x)),ml hh hz.le]
end
end Collatz.P.S0019Aux
theorem Collatz.P.S0019 : Collatz.S.S0019 := Collatz.P.S0019Aux.t1_V
