import OMAReductions.R_oeis_a176014_R1_H2_R2
-- Credit: @Yusuke-Takagi-Q
-- Lean 4.33.1 port and ordinary-time modifications by Yusuke Takagi with AI assistance.
-- Based on the proofs of Boleslav Bobčík and singletaps.
-- Original reduction by saphitv (https://github.com/lefttosolve2/open-math-agents/pull/159073).
-- Statement by Jakeybakeypants:
-- https://github.com/lefttosolve2/open-math-agents/blob/0d3dd1e191a97f7d67a7321ec026809af1a93558/statements/oeis-a176014.lean
-- Ordinary-time analysis: https://www.alphaxiv.org/abs/2612.collatz-first-hit-counts
-- Left to Solve, copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache-2.0, see LICENSE and NOTICE in lefttosolve2/open-math-agents.
-- Adapted, pruned, combined and ported to Lean 4.33.1 from
-- https://github.com/singletaps/collatz-inverse-tree-growth/tree/abebb367e66a9bc160b644778bf053689e194212/cprime
-- https://github.com/bbobcik/math/tree/db25ce5e602e91eae0480e6595f6dee304c51d9a/collatz/marked
-- Boleslav Bobčík, Uniform exact-depth limits and sharp parity laws in pruned 3x+1 trees,
-- https://doi.org/10.5281/zenodo.25619200. See also https://oeis.org/A176014.
-- The ordinary-time trial law and its probability bounds are used here.
/- MIT License for the two upstream developments
Copyright (c) 2026 singletaps
Copyright (c) 2026 Boleslav Bobčík

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the 'Software'), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial
portions of the Software.

THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT
LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO
EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE
USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
noncomputable section
namespace zc
open Finset Real
variable {ι κ:Type*} [Fintype ι] [Fintype κ]
structure Law (a:ι→ℝ):Prop where
  nonneg:∀ i,0≤ a i
  total : ∑ i,a i=1
def Dominated (a b:ι→ℝ):Prop:=∀ i,0< a i→0< b i
def ent (a:ι→ℝ):ℝ :=-(∑ i,a i*log (a i))
def kl (a b:ι→ℝ):ℝ :=∑ i,a i*(log (a i)-log (b i))
def left (Q:ι × κ→ℝ) (x:ι):ℝ :=∑ y,Q (x,y)
def right (Q:ι × κ→ℝ) (y:κ):ℝ :=∑ x,Q (x,y)
def independent (a:ι→ℝ) (b:κ→ℝ) (z:ι × κ):ℝ:=a z.1*b z.2
def mi (Q:ι × κ→ℝ):ℝ:=kl Q (independent (left Q) (right Q))
variable {a b:ι→ℝ} {d:κ→ℝ} {Q:ι × κ→ℝ}
lemma Law.zdp (ha:Law a):∃ i,0< a i:=by
  obtain ⟨i,_,h⟩:=exists_ne_zero_of_sum_ne_zero (ha.total ▸ one_ne_zero : ∑ i,a i≠0)
  exact ⟨i,lt_of_le_of_ne (ha.nonneg i) (Ne.symm h)⟩
lemma Law.zgH (ha:Law a) (i:ι):a i≤1:=by
  rw [← ha.total]
  exact single_le_sum (fun j _ => ha.nonneg j) (mem_univ i)
lemma Law.left (hQ:Law Q):Law (zc.left Q) where
  nonneg x:=sum_nonneg fun y _ => hQ.nonneg (x,y)
  total:=(Fintype.sum_prod_type Q).symm.trans hQ.total
lemma Law.right (hQ:Law Q):Law (zc.right Q) where
  nonneg y:=sum_nonneg fun x _ => hQ.nonneg (x,y)
  total:=by
    unfold zc.right
    rw [sum_comm]
    exact hQ.left.total
lemma Law.independent (ha:Law a) (hd:Law d):Law (zc.independent a d) where
  nonneg z:=mul_nonneg (ha.nonneg z.1) (hd.nonneg z.2)
  total:=by
    rw [Fintype.sum_prod_type]
    simp only [zc.independent,← mul_sum,hd.total,mul_one,ha.total]
lemma zco (hQ:Law Q) {x:ι} {y:κ} (h:0< Q (x,y)) :
    0< left Q x :=
  h.trans_le (single_le_sum (f:=fun j => Q (x,j)) (fun _ _ => hQ.nonneg _) (mem_univ y))
lemma zeq (hQ:Law Q) {x:ι} {y:κ} (h:0< Q (x,y)) :
    0< right Q y :=
  h.trans_le (single_le_sum (f:=fun i => Q (i,y)) (fun _ _ => hQ.nonneg _) (mem_univ x))
lemma zgC (hQ:Law Q):Dominated Q (independent (left Q) (right Q)):=by
  rintro ⟨x,y⟩ h
  exact mul_pos (zco hQ h) (zeq hQ h)
lemma zeH (Q:ι × κ→ℝ) (g:ι→ℝ) :
    ∑ z,Q z*g z.1 = ∑ x,left Q x*g x:=by
  rw [Fintype.sum_prod_type]
  simp only [left,sum_mul]
lemma zhX (Q:ι × κ→ℝ) (g:κ→ℝ) :
    ∑ z,Q z*g z.2 = ∑ y,right Q y*g y:=by
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [right,sum_mul]
private lemma zmz {x y:ℝ} (hx:0≤ x) (hy:0≤ y)
    (hs:0< x→0< y) (hne:x≠y):0< x*(log x-log y)-(x-y):=by
  rcases hx.eq_or_lt with hx | hx
  · subst x
    simpa using lt_of_le_of_ne hy hne
  have h:=Real.log_lt_sub_one_of_pos (div_pos (hs hx) hx)
    (mt (div_eq_one_iff_eq hx.ne').mp hne.symm)
  rw [Real.log_div (hs hx).ne' hx.ne'] at h
  have hh:=mul_lt_mul_of_pos_left h hx
  rw [mul_sub x (y/x),mul_div_cancel₀ _ hx.ne'] at hh
  linarith only [hh]
lemma zaj (ha:Law a) (hb:Law b) (hs:Dominated a b) :
    0≤ kl a b∧(kl a b=0↔ a= b):=by
  let g (i:ι):=a i*(log (a i)-log (b i))-(a i-b i)
  have gp:∀ i,a i≠b i→0< g i :=
    fun i h => zmz (ha.nonneg i) (hb.nonneg i) (hs i) h
  have gn:∀ i∈ univ,0≤ g i:=by
    intro i _
    by_cases h:a i= b i
    · simp [g,h]
    exact (gp i h).le
  have eq:kl a b = ∑ i,g i:=by
    simp only [g,sum_sub_distrib,ha.total,hb.total,sub_self,sub_zero,kl]
  refine ⟨eq.symm ▸ sum_nonneg gn,?_,?_⟩
  · rw [eq,sum_eq_zero_iff_of_nonneg gn]
    intro h
    funext i
    by_contra hn
    exact (gp i hn).ne' (h i (mem_univ i))
  · rintro rfl
    simp [kl]
lemma zL (hQ:Law Q):0≤ mi Q :=
  (zaj hQ (hQ.left.independent hQ.right) (zgC hQ)).1
lemma zgW (hQ:Law Q) :
    mi Q=0↔ Q= independent (left Q) (right Q) :=
  (zaj hQ (hQ.left.independent hQ.right) (zgC hQ)).2
lemma zbE (hQ:Law Q):mi Q= ent (left Q)+ent (right Q)-ent Q:=by
  have decomp:mi Q = ∑ z,(Q z*log (Q z)-Q z*log (left Q z.1)
      - Q z*log (right Q z.2)):=by
    apply sum_congr rfl
    rintro ⟨x,y⟩ _
    rcases (hQ.nonneg (x,y)).eq_or_lt with h | h
    · simp [← h]
    simp only [independent,Real.log_mul (zco hQ h).ne' (zeq hQ h).ne']
    ring
  rw [decomp,sum_sub_distrib,sum_sub_distrib,zeH Q (fun x => log (left Q x)),
      zhX Q (fun y => log (right Q y))]
  unfold ent
  ring
end zc
end
noncomputable section
namespace zc
open Finset Real
variable {ι:Type*} [Fintype ι] {a b:ι→ℝ} {q:ℝ}
private lemma zhW (c:ℝ) (f:ι→ℝ) :
    (∑ i,f i)/c = ∑ i,f i/c:=by
  simp only [div_eq_mul_inv,Finset.sum_mul]
def zh (q:ℝ) (a:ι→ℝ):ℝ :=∑ i,a i^q
def tilt (q:ℝ) (a:ι→ℝ) (i:ι):ℝ:=a i^q/zh q a
lemma zG (ha:Law a) (q:ℝ):0< zh q a:=by
  obtain ⟨i,hi⟩:=ha.zdp
  exact sum_pos' (fun j _ => rpow_nonneg (ha.nonneg j) _)
    ⟨i,mem_univ _,rpow_pos_of_pos hi _⟩
lemma Law.tilt (ha:Law a) (q:ℝ):Law (zc.tilt q a) where
  nonneg i:=div_nonneg (rpow_nonneg (ha.nonneg i) _) (zG ha q).le
  total:=by
    simp only [zc.tilt,← zhW]
    exact div_self (zG ha q).ne'
lemma zeI (ha:Law a) (q:ℝ) {i:ι} (hi:0< a i) :
    0< tilt q a i:=div_pos (rpow_pos_of_pos hi _) (zG ha q)
lemma zdJ (ha:Law a) (q:ℝ) {i:ι} (hi:0< a i) :
    log (tilt q a i)= q*log (a i)-log (zh q a):=by
  rw [tilt,Real.log_div (rpow_pos_of_pos hi q).ne' (zG ha q).ne',
      Real.log_rpow hi]
lemma zhG (ha:Law a) (hb:Law b) (hs:Dominated b a) (q:ℝ) :
    ent b+q*(∑ i,b i*log (a i))= log (zh q a)-kl b (tilt q a):=by
  have key:kl b (tilt q a) =
      ∑ i,(b i*log (b i)-q*(b i*log (a i))+b i*log (zh q a)):=by
    apply sum_congr rfl
    intro i _
    rcases (hb.nonneg i).eq_or_lt with h | h
    · simp [← h]
    rw [zdJ ha q (hs i h)]
    ring
  rw [key,sum_add_distrib,sum_sub_distrib,← mul_sum,
      ← sum_mul,hb.total,one_mul,ent]
  ring
lemma zhH (ha:Law a) (hb:Law b) (hs:Dominated b a) (q:ℝ) :
    ent b+q*(∑ i,b i*log (a i))≤ log (zh q a):=by
  rw [zhG ha hb hs]
  exact sub_le_self _ (zaj hb (ha.tilt q) (fun i h => zeI ha q (hs i h))).1
lemma zqd (ha:Law a) (hb:Law b) (hs:Dominated b a) (hq:0≤ q) :
    ent b+q*(∑ i,b i*log (a i)) ≤ -(q-1)*ent b:=by
  have hh:=(zaj hb ha hs).1
  simp only [kl,mul_sub,sum_sub_distrib] at hh
  unfold ent
  linarith only [mul_nonneg hq hh]
variable {G:Type*} [Fintype G] [AddCommGroup G]
def shear (Q:G × G→ℝ) (z:G × G):ℝ:=Q (z.1-z.2,z.2)
def convolve (a b:G→ℝ):G→ℝ:=left (shear (independent a b))
lemma zev (Q:G × G→ℝ) (f:G × G→ℝ) :
    ∑ z,shear Q z*f z = ∑ z:G × G,Q z*f (z.1+z.2,z.2):=by
  let e:G × G ≃ G × G :=
    { toFun:=fun p => (p.1-p.2,p.2)
      invFun:=fun p => (p.1+p.2,p.2)
      left_inv:=by intro p; simp
      right_inv:=by intro p; simp }
  exact Fintype.sum_equiv e _ _ (by intro p; simp [e,shear])
lemma zhJ (Q:G × G→ℝ):right (shear Q)= right Q:=by
  funext y
  simpa [right,shear,sub_eq_add_neg] using
    (Equiv.sum_comp (Equiv.addRight (-y)) (fun x => Q (x,y)))
lemma zhK (Q:G × G→ℝ) : ∑ z,shear Q z = ∑ z,Q z:=by
  simpa using zev Q (fun _ => 1)
lemma Law.shear {Q:G × G→ℝ} (hQ:Law Q):Law (zc.shear Q) where
  nonneg _:=hQ.nonneg _
  total:=(zhK Q).trans hQ.total
lemma Law.convolve {a b:G→ℝ} (ha:Law a) (hb:Law b) :
    Law (zc.convolve a b):=(ha.independent hb).shear.left
def gibbs (q:ℝ) (a b:G→ℝ) (v:G × G):ℝ :=
  a v.1*b v.2*convolve a b (v.1+v.2)^(q-1)/zh q (convolve a b)
section
variable {a b:G→ℝ}
lemma zgo (ha:Law a) (hb:Law b) (hq:1< q) :
    left (shear (gibbs q a b))= tilt q (convolve a b):=by
  funext z
  let c:=convolve a b
  have hc:=ha.convolve hb
  have hz:c z*c z^(q-1)= c z^q:=by
    rcases (hc.nonneg z).eq_or_lt with h | h
    · change 0= c z at h
      rw [← h,zero_mul,Real.zero_rpow (by linarith:q≠0)]
    · rw [Real.rpow_sub_one h.ne',mul_div_cancel₀ _ h.ne']
  simp only [left,shear,gibbs,tilt,sub_add_cancel,← zhW,← sum_mul]
  exact congrArg (fun x => x/zh q c) hz
lemma zbc (ha:Law a) (hb:Law b) (hq:1< q) :
    Law (gibbs q a b) where
  nonneg v:=div_nonneg
    (mul_nonneg (mul_nonneg (ha.nonneg _) (hb.nonneg _))
      (rpow_nonneg ((ha.convolve hb).nonneg _) _)) (zG (ha.convolve hb) q).le
  total:=by
    rw [← zhK,Fintype.sum_prod_type]
    change ∑ z,left (shear (gibbs q a b)) z=1
    rw [zgo ha hb hq]
    exact ((ha.convolve hb).tilt q).total
private lemma zlO (ha:Law a) (hb:Law b) (hq:1< q)
    (x y:G) (h:0< gibbs q a b (x,y)) :
    0< a x∧0< b y∧0< convolve a b (x+y):=by
  refine ⟨?_,?_,?_⟩
  · rcases (ha.nonneg x).eq_or_lt with z | z
    · simp [gibbs,← z] at h
    exact z
  · rcases (hb.nonneg y).eq_or_lt with z | z
    · simp [gibbs,← z] at h
    exact z
  · rcases ((ha.convolve hb).nonneg (x+y)).eq_or_lt with z | z
    · simp [gibbs,← z,Real.zero_rpow (sub_pos.mpr hq).ne'] at h
    exact z
lemma zdu (ha:Law a) (hb:Law b) (_hq:1< q) :
    Dominated (left (gibbs q a b)) (tilt q a)∧ Dominated (right (gibbs q a b)) b:=by
  constructor
  · intro x hx
    apply zeI ha
    rcases (ha.nonneg x).eq_or_lt with ha' | ha'
    · simp [left,gibbs,← ha'] at hx
    exact ha'
  · intro y hy
    rcases (hb.nonneg y).eq_or_lt with hb' | hb'
    · simp [right,gibbs,← hb'] at hy
    exact hb'
end
section
variable {a b:G→ℝ}
private lemma zlP (ha:Law a) (hb:Law b) (hq:1< q)
    (x y:G) (h:0< gibbs q a b (x,y)) :
    log (zh q a/zh q (convolve a b)) =
    (log (left (gibbs q a b) x)-log (tilt q a x)) +
    q*(log (right (gibbs q a b) y)-log (b y)) +
    (log (gibbs q a b (x,y)) -
      log (independent (left (gibbs q a b)) (right (gibbs q a b)) (x,y))) +
    (q-1)*(log (shear (gibbs q a b) (x+y,y)) -
      log (independent (left (shear (gibbs q a b))) (right (shear (gibbs q a b))) (x+y,y))):=by
  obtain ⟨hx,hy,hc⟩:=zlO ha hb hq x y h
  have hQ:=zbc ha hb hq
  have hL:=zco hQ h
  have hR:=zeq hQ h
  have hS:=zeI (ha.convolve hb) q hc
  have hW:log (gibbs q a b (x,y)) =
      log (a x)+log (b y)+(q-1)*log (convolve a b (x+y))
        - log (zh q (convolve a b)):=by
    change log (a x*b y*convolve a b (x+y)^(q-1)/zh q (convolve a b))=_
    rw [Real.log_div (mul_pos (mul_pos hx hy) (rpow_pos_of_pos hc _)).ne'
      (zG (ha.convolve hb) _).ne',
      Real.log_mul (mul_pos hx hy).ne' (rpow_pos_of_pos hc _).ne',
      Real.log_mul hx.ne' hy.ne',Real.log_rpow hc]
  rw [zgo ha hb hq,zhJ]
  simp only [independent,Real.log_mul hL.ne' hR.ne',Real.log_mul hS.ne' hR.ne',
    Real.log_div (zG ha q).ne' (zG (ha.convolve hb) q).ne',
    zdJ ha q hx,zdJ (ha.convolve hb) q hc,shear,add_sub_cancel_right,hW]
  ring
lemma zdt (ha:Law a) (hb:Law b) (hq:1< q) :
    log (zh q a/zh q (convolve a b)) =
      kl (left (gibbs q a b)) (tilt q a)+q*kl (right (gibbs q a b)) b +
      mi (gibbs q a b)+(q-1)*mi (shear (gibbs q a b)):=by
  let J:=gibbs q a b
  let L x:=log (left J x)-log (tilt q a x)
  let R y:=log (right J y)-log (b y)
  let I (P:G × G→ℝ) (z:G × G) :=
    log (P z)-log (independent (left P) (right P) z)
  let c:=log (zh q a/zh q (convolve a b))
  have hJ:Law J:=zbc ha hb hq
  have hpt (z:G × G) :
      J z*c= J z*L z.1+q*(J z*R z.2)+J z*I J z +
        (q-1)*(J z*I (shear J) (z.1+z.2,z.2)):=by
    rcases (hJ.nonneg z).eq_or_lt with hz | hz
    · simp only [← hz,zero_mul,mul_zero,zero_add]
    obtain ⟨x,y⟩:=z
    have hh:c= L x+q*R y+I J (x,y)+(q-1)*I (shear J) (x+y,y) :=
      zlP ha hb hq x y hz
    rw [hh]
    dsimp only
    ring
  have hsum:=Finset.sum_congr (s₁:=univ) rfl (fun z _ => hpt z)
  rw [← sum_mul,hJ.total,one_mul,sum_add_distrib,sum_add_distrib,
    sum_add_distrib,← mul_sum,← mul_sum,zeH J L,zhX J R,
    ← zev J (I (shear J))] at hsum
  exact hsum
lemma zgn (ha:Law a) (hb:Law b) (hq:1< q) :
    0≤ log (zh q a/zh q (convolve a b)):=by
  have hJ:=zbc ha hb hq
  obtain ⟨hl,hr⟩:=zdu ha hb hq
  rw [zdt ha hb hq]
  exact add_nonneg (add_nonneg (add_nonneg (zaj hJ.left (ha.tilt q) hl).1
    (mul_nonneg (by linarith) (zaj hJ.right hb hr).1)) (zL hJ))
    (mul_nonneg (by linarith) (zL hJ.shear))
end
end zc
end
noncomputable section
namespace zc
open Finset Real
variable {ι κ:Type*} [Fintype ι] [Fintype κ]
def push [DecidableEq κ] (f:ι→κ) (a:ι→ℝ) (j:κ):ℝ :=
  ∑ i,if f i= j then a i else 0
lemma Law.push [DecidableEq κ] {a:ι→ℝ} (ha:Law a) (f:ι→κ) :
    Law (zc.push f a) where
  nonneg j:=by
    apply sum_nonneg
    intro i _
    split
    · exact ha.nonneg i
    · exact le_rfl
  total:=by
    unfold zc.push
    rw [sum_comm]
    simpa using ha.total
lemma zkV [DecidableEq κ] {a:ι→ℝ} (ha:Law a)
    {f:ι→κ} (h:0< ent (push f a)) :
    ∃ u v,0< a u∧0< a v∧ f u≠f v:=by
  obtain ⟨u,hu⟩:=ha.zdp
  by_contra hn
  have eq (j:κ):push f a j= if f u= j then 1 else 0:=by
    calc
      push f a j = ∑ i,if f u= j then a i else 0:=by
        apply sum_congr rfl
        intro i _
        rcases (ha.nonneg i).eq_or_lt with hi | hi
        · simp [← hi]
        have hv:f u= f i:=by
          by_contra he
          exact hn ⟨u,i,hu,hi,he⟩
        rw [hv]
      _=_:=by by_cases hj:f u= j <;> simp [hj,ha.total]
  have hz:ent (push f a)=0:=by
    unfold ent
    rw [neg_eq_zero]
    apply sum_eq_zero
    intro j _
    rw [eq]
    split <;> simp
  exact h.ne' hz
variable {G:Type*} [Fintype G] [AddCommGroup G]
lemma znu {Q:G × G→ℝ} (hQ:Law Q)
    (hzero:mi Q+mi (shear Q)=0)
    {u v:G} (hu:0< right Q u) (hv:0< right Q v) (x:G) :
    left Q (x+(u-v))= left Q x:=by
  have h1:=(zgW hQ).mp (by linarith [zL hQ,zL hQ.shear])
  have h2:=(zgW hQ.shear).mp (by linarith [zL hQ,zL hQ.shear])
  have he (w:G) (hw:0< right Q w) (a:G) :
      left Q a= left (shear Q) (a+w):=by
    apply mul_right_cancel₀ hw.ne'
    calc
      _= Q (a,w):=(congrFun h1 (a,w)).symm
      _= shear Q (a+w,w):=by simp [shear]
      _=_:=by
        have H:=congrFun h2 (a+w,w)
        rw [zhJ] at H
        exact H
  rw [he v hv,he u hu]
  simp [add_assoc]
lemma zmG (α:Type*) [Fintype α]:IsCompact {a:α→ℝ | Law a}:=by
  have hc:IsClosed {a:α→ℝ | Law a}:=by
    have he:{a:α→ℝ | Law a} =
        {a | ∀ i,0≤ a i} ∩ {a | ∑ i,a i=1}:=by
      ext x
      exact ⟨fun h => ⟨h.nonneg,h.total⟩,fun h => ⟨h.1,h.2⟩⟩
    rw [he,Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  refine (isCompact_Icc (a:=(0:α→ℝ)) (b:=1)).of_isClosed_subset hc ?_
  intro a ha
  exact ⟨fun i => ha.nonneg i,fun i => ha.zgH i⟩
lemma zbx:Continuous (ent (ι:=ι)) :=
  (continuous_finsetSum _ fun i _ => continuous_mul_log.comp (continuous_apply i)).neg
omit [Fintype ι] in
lemma zft:Continuous (left (ι:=ι) (κ:=κ)) :=
  continuous_pi fun x => continuous_finsetSum _ fun y _ => continuous_apply (x,y)
omit [Fintype κ] in
lemma zfv:Continuous (right (ι:=ι) (κ:=κ)) :=
  continuous_pi fun y => continuous_finsetSum _ fun x _ => continuous_apply (x,y)
omit [Fintype κ] in
lemma zkd [DecidableEq κ] (f:ι→κ):Continuous (push f):=by
  apply continuous_pi
  intro j
  apply continuous_finsetSum
  intro i _
  by_cases hj:f i= j
  · simp only [hj,ite_true]
    exact continuous_apply i
  · simp only [hj,ite_false]
    exact continuous_const
omit [Fintype G] in
lemma zke:Continuous (shear (G:=G)) :=
  continuous_pi fun z => continuous_apply (z.1-z.2,z.2)
def miExt (Q:ι × κ→ℝ):ℝ:=ent (left Q)+ent (right Q)-ent Q
lemma zfu:Continuous (miExt (ι:=ι) (κ:=κ)) :=
  ((zbx.comp zft).add (zbx.comp zfv)).sub
    zbx
lemma zaU (p:ℕ) [hp:Fact p.Prime]:0< log p:=by
  apply Real.log_pos
  exact_mod_cast hp.out.one_lt
end zc
end
noncomputable section
namespace zc
open Finset Real
variable {ι:Type*} [Fintype ι] {a b:ι→ℝ}
lemma zfT (ha:Law a):ent a≤ log (Fintype.card ι):=by
  obtain ⟨i,_⟩:=ha.zdp
  let _:Nonempty ι:=⟨i⟩
  have hc:0<(Fintype.card ι:ℝ):=Nat.cast_pos.mpr Fintype.card_pos
  let u:=fun _:ι => (Fintype.card ι:ℝ)⁻¹
  have hu:Law u:=by
    refine ⟨fun _ => (inv_pos.mpr hc).le,?_⟩
    simp only [u,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hc.ne']
  have h:=(zaj ha hu (fun _ _ => inv_pos.mpr hc)).1
  simp only [kl,u,log_inv,sub_neg_eq_add,mul_add,sum_add_distrib,← sum_mul,
    ha.total,one_mul] at h
  unfold ent
  linarith
lemma zfC (ha:Law a) (hs:Dominated a b) {t:ℝ}
    (hb:∀ i,b i≤ exp (-t)):t≤ ent a+kl a b:=by
  have hs' : ∑ i,a i*log (b i) ≤ ∑ i,a i*(-t):=by
    apply sum_le_sum
    intro i _
    rcases (ha.nonneg i).eq_or_lt with h | h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_iff_le_exp (hs i h)).mpr (hb i)) h.le
  rw [← sum_mul,ha.total,one_mul] at hs'
  simp only [ent,kl,mul_sub,sum_sub_distrib]
  linarith
section
variable {G:Type*} [Fintype G] [AddCommGroup G] {a b:G→ℝ} {q t:ℝ}
lemma zlN (ha:Law a) (hb:Law b) (hq:1< q)
    (ht:∀ y,b y≤ exp (-t)) :
    let Q:=gibbs q a b
    let L:=log (zh q a/zh q (convolve a b))
    mi Q+mi (shear Q)≤ L+L/(q-1) ∧
    kl (left Q) (tilt q a)+kl (right Q) b≤ L ∧
    t-L≤ ent Q-ent (left Q):=by
  let Q:=gibbs q a b
  let L:=log (zh q a/zh q (convolve a b))
  have hQ:Law Q:=zbc ha hb hq
  obtain ⟨hl,hr⟩:=zdu ha hb hq
  have hx:0≤ kl (left Q) (tilt q a):=(zaj hQ.left (ha.tilt q) hl).1
  have hy:0≤ kl (right Q) b:=(zaj hQ.right hb hr).1
  have he:L= kl (left Q) (tilt q a)+q*kl (right Q) b +
      mi Q+(q-1)*mi (shear Q):=zdt ha hb hq
  have hm:=zL hQ
  have ht':=mul_nonneg (sub_pos.mpr hq).le (zL hQ.shear)
  have hy':=mul_nonneg (sub_pos.mpr hq).le hy
  have hu:mi Q≤ L:=by linarith only [he,hx,hy,ht',hy']
  have hv:mi (shear Q)≤ L/(q-1):=by
    apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
    linarith only [he,hx,hy,hm,hy']
  refine ⟨add_le_add hu hv,?_,?_⟩
  · change kl (left Q) (tilt q a)+kl (right Q) b≤ L
    linarith only [he,hm,ht',hy']
  · change t-L≤ ent Q-ent (left Q)
    linarith only [he,hx,ht',hy',zbE hQ,zfC hQ.right hr ht]
end
section
variable {p D:ℕ} [Fact p.Prime] {ω ξ:ℝ}
end
section
variable {p D:ℕ} [Fact p.Prime] {ω ξ q σ Δ:ℝ}
end
end zc
end
noncomputable section
namespace zc
open Finset Real
variable {Ω α β γ:Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] {Q:Ω→ℝ}
def pair (X:Ω→α) (Y:Ω→β) (v:Ω):α × β:=(X v,Y v)
def SameInfo (A:Ω→α) (B:Ω→β):Prop:=∀ u v,A u= A v↔ B u= B v
def H (Q:Ω→ℝ) (X:Ω→α):ℝ:=ent (push X Q)
def cond (Q:Ω→ℝ) (P:Ω→α) (X:Ω→β) (p:α) (x:β):ℝ :=
  push (pair P X) Q (p,x)/push P Q p
def condH (Q:Ω→ℝ) (P:Ω→α) (X:Ω→β):ℝ :=
  ∑ p,push P Q p*ent (cond Q P X p)
lemma zei (X:Ω→α) (Q:Ω→ℝ) (g:α→ℝ) :
    ∑ x,push X Q x*g x = ∑ v,Q v*g (X v):=by
  simp only [push,sum_mul]
  rw [sum_comm]
  simp [ite_mul]
omit [Fintype α] in
lemma zak (hQ:Law Q) (X:Ω→α) {v:Ω} (hv:0< Q v) :
    0< push X Q (X v):=by
  apply sum_pos'
  · intro i _
    split
    · exact hQ.nonneg _
    · exact le_rfl
  · exact ⟨v,mem_univ _,by simp [hv]⟩
lemma H_eq (X:Ω→α) (Q:Ω→ℝ) :
    H Q X = -(∑ v,Q v*log (push X Q (X v))):=by
  rw [H,ent,zei X Q (fun x => log (push X Q x))]
omit [Fintype α] [Fintype β] in
lemma SameInfo.mass {X:Ω→α} {Y:Ω→β} (h:SameInfo X Y) (Q:Ω→ℝ) (v:Ω) :
    push X Q (X v)= push Y Q (Y v):=by
  apply sum_congr rfl
  intro w _
  simp only [h w v]
lemma SameInfo.H_eq {X:Ω→α} {Y:Ω→β} (h:SameInfo X Y) (Q:Ω→ℝ) :
    H Q X= H Q Y:=by
  rw [zc.H_eq,zc.H_eq]
  simp only [h.mass Q]
omit [Fintype α] in
lemma zcp (X:Ω→α) (Y:Ω→β) (Q:Ω→ℝ) :
    left (push (pair X Y) Q)= push X Q:=by
  funext x
  unfold left push
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases h:X v= x <;> simp [pair,h]
omit [Fintype β] in
lemma zpI (X:Ω→α) (Y:Ω→β) (Q:Ω→ℝ) :
    right (push (pair X Y) Q)= push Y Q:=by
  funext y
  unfold right push
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases h:Y v= y <;> simp [pair,h]
lemma zdO (hQ:Law Q) (X:Ω→α) (Y:Ω→β) :
    mi (push (pair X Y) Q)= H Q X+H Q Y-H Q (pair X Y):=by
  rw [zbE (hQ.push _),zcp,zpI]
  rfl
lemma Law.cond (hQ:Law Q) (P:Ω→α) (X:Ω→β) {p:α}
    (hp:0< zc.push P Q p):Law (zc.cond Q P X p) where
  nonneg x:=div_nonneg ((hQ.push _).nonneg _) hp.le
  total:=by
    simp only [zc.cond,div_eq_mul_inv,← sum_mul]
    change zc.left (zc.push (pair P X) Q) p*_=_
    rw [zcp,mul_inv_cancel₀ hp.ne']
omit [Fintype α] [Fintype β] in
lemma zfq (hQ:Law Q) (P:Ω→α) (X:Ω→β) {v:Ω} (hv:0< Q v) :
    0< cond Q P X (P v) (X v) :=
  div_pos (zak hQ (pair P X) hv) (zak hQ P hv)
lemma zjX (hQ:Law Q) (P:Ω→α) (X:Ω→β) (p:α) (x:β) :
    push P Q p*cond Q P X p x= push (pair P X) Q (p,x):=by
  rcases ((hQ.push P).nonneg p).eq_or_lt with h | h
  · have hz:push (pair P X) Q (p,x)=0:=by
      apply le_antisymm _ ((hQ.push _).nonneg _)
      by_contra! ht
      have hl:=zco (hQ.push (pair P X)) ht
      rw [zcp] at hl
      exact hl.ne h
    rw [← h,zero_mul,hz]
  · exact mul_div_cancel₀ _ h.ne'
lemma zfs (hQ:Law Q) (P:Ω→α) (X:Ω→β) (g:α→β→ℝ) :
    (∑ p,push P Q p * ∑ x,cond Q P X p x*g p x) =
    ∑ v,Q v*g (P v) (X v):=by
  have he:=zei (pair P X) Q (fun z => g z.1 z.2)
  rw [Fintype.sum_prod_type] at he
  simp only [mul_sum,← mul_assoc,zjX hQ]
  exact he
lemma zZ (hQ:Law Q) (P:Ω→α) (X:Ω→β) :
    condH Q P X= H Q (pair P X)-H Q P:=by
  have he:condH Q P X = -(∑ v,Q v*log (cond Q P X (P v) (X v))):=by
    simp only [condH,ent,mul_neg,sum_neg_distrib,
      zfs hQ P X (fun p x => log (cond Q P X p x))]
  rw [he,H_eq,H_eq,neg_sub_neg,← neg_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro v _
  rcases (hQ.nonneg v).eq_or_lt with hv | hv
  · simp [← hv]
  change Q v*log (push (pair P X) Q (pair P X v)/push P Q (P v))=_
  rw [Real.log_div (zak hQ (pair P X) hv).ne' (zak hQ P hv).ne',mul_sub]
omit [Fintype α] [Fintype β] in
lemma zdE (Q:Ω→ℝ) (P:Ω→α) (X:Ω→β) (Y:Ω→γ) (p:α) :
    left (cond Q P (pair X Y) p)= cond Q P X p:=by
  funext x
  simp only [left,cond,div_eq_mul_inv,← sum_mul]
  congr 1
  unfold push
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases hp:P v= p <;> by_cases hx:X v= x <;> simp [pair,hp,hx]
omit [Fintype α] [Fintype γ] in
lemma zhw (Q:Ω→ℝ) (P:Ω→α) (X:Ω→β) (Y:Ω→γ) (p:α) :
    right (cond Q P (pair X Y) p)= cond Q P Y p:=by
  funext y
  simp only [right,cond,div_eq_mul_inv,← sum_mul]
  congr 1
  unfold push
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  by_cases hp:P v= p <;> by_cases hy:Y v= y <;> simp [pair,hp,hy]
lemma zfp (hQ:Law Q) (P:Ω→α) (X:Ω→β) (Y:Ω→γ) :
    ∑ p,push P Q p*mi (cond Q P (pair X Y) p) =
    condH Q P X+condH Q P Y-condH Q P (pair X Y):=by
  simp only [condH,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rcases ((hQ.push P).nonneg p).eq_or_lt with hp | hp
  · simp [← hp]
  rw [zbE (hQ.cond P _ hp),zdE,zhw,mul_sub,mul_add]
lemma zfr (hQ:Law Q) (P:Ω→α) (X:Ω→β) (Y:Ω→γ) :
    condH Q P (pair X Y)≤ condH Q P X+condH Q P Y:=by
  rw [← sub_nonneg,← zfp hQ]
  apply sum_nonneg
  intro p _
  rcases ((hQ.push P).nonneg p).eq_or_lt with hp | hp
  · simp [← hp]
  exact mul_nonneg hp.le (zL (hQ.cond P _ hp))
lemma zcb (hQ:Law Q) {P:Ω→α} {A:Ω→β} (X:Ω→γ)
    (h:∀ u v,P u= P v→ A u= A v):condH Q P X≤ condH Q A X:=by
  have h1:SameInfo (pair A P) P:=by
    intro u v
    simp only [pair,Prod.mk.injEq]
    exact ⟨fun hs => hs.2,fun hp => ⟨h u v hp,hp⟩⟩
  have h2:SameInfo (pair A (pair P X)) (pair P X):=by
    intro u v
    simp only [pair,Prod.mk.injEq]
    exact ⟨fun hs => hs.2,fun hp => ⟨h u v hp.1,hp⟩⟩
  have he:=zfr hQ A P X
  rw [zZ hQ A (pair P X),zZ hQ A P,h1.H_eq,h2.H_eq] at he
  rw [zZ hQ P X]
  linarith only [he]
end zc
end
noncomputable section
namespace zc
open Finset Real
variable {Ω α β γ α' β' τ:Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [Fintype α'] [Fintype β'] [Fintype τ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq α'] [DecidableEq β'] [DecidableEq τ] {Q:Ω→ℝ}
lemma zgV (hQ:Law Q) {P:Ω→γ} {A:Ω→α} {B:Ω→β}
    {A':Ω→α'} {B':Ω→β'} {U X Y:Ω→τ}
    (hp:SameInfo P (pair A B))
    (ha:SameInfo A' (pair A U)) (hb:SameInfo B' (pair B Y))
    (hu:SameInfo (pair P U) (pair P X)) :
    ∑ p,push P Q p*mi (cond Q P (pair X Y) p) ≤
      mi (push (pair A' B') Q)-mi (push (pair A B) Q):=by
  have h1:=zcb hQ U (P:=P) (A:=A)
    (fun u v h => congrArg Prod.fst ((hp u v).mp h))
  have h2:=zcb hQ Y (P:=P) (A:=B)
    (fun u v h => congrArg Prod.snd ((hp u v).mp h))
  have he:SameInfo (pair A' B') (pair P (pair X Y)):=by
    intro u v
    have hp':=hp u v
    have ha':=ha u v
    have hb':=hb u v
    have hu':=hu u v
    simp only [pair,Prod.mk.injEq] at hp' ha' hb' hu' ⊢
    rw [ha',hb']
    constructor
    · rintro ⟨⟨hA,hU⟩,⟨hB,hY⟩⟩
      have h:=hp'.mpr ⟨hA,hB⟩
      exact ⟨h,(hu'.mp ⟨h,hU⟩).2,hY⟩
    · rintro ⟨h,hX,hY⟩
      exact ⟨⟨(hp'.mp h).1,(hu'.mpr ⟨h,hX⟩).2⟩,(hp'.mp h).2,hY⟩
  rw [zZ hQ,zZ hQ,hu.H_eq,← ha.H_eq] at h1
  rw [zZ hQ,zZ hQ,← hb.H_eq] at h2
  rw [zfp hQ,zZ hQ,zZ hQ,zZ hQ,
      zdO hQ,zdO hQ,he.H_eq,← hp.H_eq]
  linarith only [h1,h2]
variable {G:Type*} [AddCommGroup G] [DecidableEq G]
omit [Fintype γ] in
lemma zjZ (P:Ω→γ) (X Y:Ω→ G) (Q:Ω→ℝ) (p:γ) :
    shear (cond Q P (pair X Y) p)= cond Q P (pair (fun v => X v+Y v) Y) p:=by
  funext z
  obtain ⟨x,y⟩:=z
  simp only [shear,cond]
  congr 1
  apply sum_congr rfl
  intro v _
  by_cases h:Y v= y <;> simp [pair,h,eq_sub_iff_add_eq]
omit [Fintype γ] [DecidableEq γ] [DecidableEq G] [Fintype Ω] in
lemma SameInfo.translate (P:Ω→γ) (X:Ω→ G) (c:γ→ G) :
    SameInfo (pair P (fun v => X v+c (P v))) (pair P X):=by
  intro u v
  by_cases h:P u= P v <;> simp [pair,h]
end zc
end
noncomputable section
namespace zc.ModBlock
open Finset Real
variable {p m:ℕ} [NeZero p]
def low (k:ℕ) (x:ZMod (p^m)):ZMod (p^k):=x.val
def block (k D:ℕ) (x:ZMod (p^m)):ZMod (p^D):=↑(x.val/p^k)
def carry {k:ℕ} (D:ℕ) (s:ZMod (p^k) × ZMod (p^k)):ZMod (p^D) :=
  if p^k≤ s.1.val+s.2.val then 1 else 0
lemma zdL (x:ZMod (p^m)):low m x= x:=ZMod.natCast_zmod_val x
lemma zgR {k:ℕ} (hk:k≤ m) (x y:ZMod (p^m)) :
    low k (x+y)= low k x+low k y:=by
  unfold low
  rw [← Nat.cast_add,ZMod.natCast_eq_natCast_iff,ZMod.val_add]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p hk)
lemma zjl {k D:ℕ} (h:k+D≤ m) (x y:ZMod (p^m)) :
    block k D (x+y)= block k D x+block k D y+carry D (low k x,low k y):=by
  have hk:0< p^k:=pow_pos (NeZero.pos p) _
  have hmod (a:ℕ):a % p^m/p^k % p^D= a/p^k % p^D:=by
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self a,← pow_add,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p h)]
  have he:block k D (x+y)=(↑((x.val+y.val)/p^k):ZMod (p^D)):=by
    unfold block
    rw [ZMod.natCast_eq_natCast_iff,ZMod.val_add]
    exact hmod _
  rw [he,Nat.add_div hk]
  simp only [block,carry,low,ZMod.val_natCast,Nat.cast_add]
  split <;> simp
omit [NeZero p] in
lemma zcu (k D:ℕ) (x y:ZMod (p^m)) :
    low (k+D) x= low (k+D) y↔ low k x= low k y∧ block k D x= block k D y:=by
  simp only [low,block,ZMod.natCast_eq_natCast_iff,Nat.ModEq,pow_add]
  constructor
  · intro h
    have h1:=congrArg (fun a:ℕ => a % p^k) h
    have h2:=congrArg (fun a:ℕ => a/p^k) h
    simp only [Nat.mod_mul_right_mod] at h1
    simp only [Nat.mod_mul_right_div_self] at h2
    exact ⟨h1,h2⟩
  · rintro ⟨h1,h2⟩
    rw [Nat.mod_mul,Nat.mod_mul (x:=y.val),h1,h2]
variable {Ω:Type*}
omit [NeZero p] in
lemma zct (X:Ω→ ZMod (p^m)) {k l:ℕ} (hk:k≤ l) :
    SameInfo (low l ∘ X) (pair (low k ∘ X) (block k (l-k) ∘ X)):=by
  intro u v
  simp only [Function.comp_apply,pair,Prod.mk.injEq]
  have hh:=zcu k (l-k) (X u) (X v)
  rw [Nat.add_sub_of_le hk] at hh
  exact hh
lemma zng (X Y:Ω→ ZMod (p^m)) {k:ℕ} (hk:k≤ m) :
    SameInfo (pair (low k ∘ X) (low k ∘ Y))
      (pair (low k ∘ (fun v => X v+Y v)) (low k ∘ Y)):=by
  intro u v
  simp only [pair,Prod.mk.injEq,Function.comp_apply,zgR hk]
  by_cases h:low k (Y u)= low k (Y v) <;> simp [h]
def past (k:ℕ) (X Y:Ω→ ZMod (p^m)):=pair (low k ∘ X) (low k ∘ Y)
def current (k D:ℕ) (X Y:Ω→ ZMod (p^m)):=pair (block k D ∘ X) (block k D ∘ Y)
variable [Fintype Ω] {Q:Ω→ℝ}
lemma zln (hQ:Law Q) (X Y:Ω→ ZMod (p^m)) {k l:ℕ} (hk:k≤ l) :
    ∑ s,push (past k X Y) Q s *
        mi (cond Q (past k X Y) (current k (l-k) X Y) s) ≤
      mi (push (past l X Y) Q)-mi (push (past k X Y) Q) :=
  zgV hQ (fun _ _ => Iff.rfl) (zct X hk)
    (zct Y hk) (fun _ _ => Iff.rfl)
lemma zra (hQ:Law Q) (X Y:Ω→ ZMod (p^m)) {k l:ℕ}
    (hk:k≤ l) (hl:l≤ m) :
    ∑ s,push (past k X Y) Q s *
        mi (shear (cond Q (past k X Y) (current k (l-k) X Y) s)) ≤
      mi (push (past l (fun v => X v+Y v) Y) Q) -
      mi (push (past k (fun v => X v+Y v) Y) Q):=by
  let Z:=fun v => X v+Y v
  let Xb:=block k (l-k) ∘ X
  let Yb:=block k (l-k) ∘ Y
  have he:block k (l-k) ∘ Z =
      fun v => Xb v+Yb v+carry (l-k) (past k X Y v):=by
    funext v
    exact zjl (by omega) _ _
  have hu:SameInfo (pair (past k X Y) (block k (l-k) ∘ Z))
      (pair (past k X Y) (fun v => Xb v+Yb v)):=by
    rw [he]
    exact SameInfo.translate (past k X Y) _ (carry _)
  simp only [current,zjZ]
  exact zgV hQ (zng X Y (hk.trans hl)) (zct Z hk)
    (zct Y hk) hu
end zc.ModBlock
end
noncomputable section
namespace zc
open Finset Real
variable {Ω α β:Type*} [Fintype Ω] [Fintype α] [Fintype β]
  [DecidableEq α] [DecidableEq β] {Q:Ω→ℝ}
omit [Fintype α] in
lemma zhn (hQ:Law Q) (A:Ω→α) (x:α) :
    0< push A Q x↔∃ v,A v= x∧0< Q v:=by
  constructor
  · intro h
    obtain ⟨v,_,hv⟩:=exists_ne_zero_of_sum_ne_zero h.ne'
    by_cases he:A v= x
    · simp only [he,ite_true] at hv
      exact ⟨v,he,lt_of_le_of_ne (hQ.nonneg _) hv.symm⟩
    · simp [he] at hv
  · rintro ⟨v,rfl,hv⟩
    exact zak hQ A hv
omit [Fintype β] in
lemma zjY (hQ:Law Q) (P:Ω→α) (X:Ω→β) (s:α) (x:β) :
    0< cond Q P X s x↔∃ v,P v= s∧ X v= x∧0< Q v:=by
  constructor
  · intro h
    have hx:0< push (pair P X) Q (s,x):=by
      by_contra! hn
      exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn ((hQ.push _).nonneg _)) h
    obtain ⟨v,hv,hv'⟩:=(zhn hQ _ _).mp hx
    exact ⟨v,congrArg Prod.fst hv,congrArg Prod.snd hv,hv'⟩
  · rintro ⟨v,rfl,rfl,hv⟩
    exact zfq hQ P X hv
lemma zjW (hQ:Law Q) (P:Ω→α) (X:Ω→β) :
    condH Q P X≤ log (Fintype.card β):=by
  have he:condH Q P X ≤ ∑ s,push P Q s*log (Fintype.card β):=by
    apply sum_le_sum
    intro s _
    rcases ((hQ.push P).nonneg s).eq_or_lt with hs | hs
    · simp [← hs]
    exact mul_le_mul_of_nonneg_left (zfT (hQ.cond P X hs)) hs.le
  rwa [← sum_mul,(hQ.push P).total,one_mul] at he
variable {γ:Type*} [Fintype γ] [DecidableEq γ]
omit [Fintype α] [Fintype γ] in
lemma zoY (P:Ω→α) (X:Ω→β) (f:β→γ) (s:α) (Q:Ω→ℝ) :
    push f (cond Q P X s)= cond Q P (f ∘ X) s:=by
  funext y
  have hi (P:Prop) [Decidable P] (x z:ℝ) :
      (if P then x*z else 0)=(if P then x else 0)*z:=by split <;> simp
  simp only [push,cond,div_eq_mul_inv,hi,← sum_mul]
  congr 1
  simp only [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_eq_single (X v)]
  · by_cases h:P v= s <;> simp [pair,h]
  · intro x _ hx
    simp [pair,Ne.symm hx]
  · simp
lemma zeg [DecidableEq Ω] (Q:Ω→ℝ):push id Q= Q:=by
  funext v
  simp [push]
omit [Fintype α] in
lemma zho [Subsingleton α] (hQ:Law Q) (P:Ω→α) (x:α) :
    push P Q x=1:=by
  simp [push,Subsingleton.elim (P _) x,hQ.total]
lemma zeQ [Subsingleton α] (hQ:Law Q) (P:Ω→α) :
    H Q P=0:=by
  simp [H_eq,zho hQ]
namespace ModBlock
variable {p m:ℕ} [NeZero p] {a:ZMod (p^m)→ℝ}
  (X Y:Ω→ ZMod (p^m))
def zS (Q:Ω→ℝ) (k:ℕ):ℝ :=
  H Q (past k X Y)-H Q (low k ∘ Y)
lemma zhi (hQ:Law Q) (k D:ℕ) :
    zS X Y Q (k+D)-zS X Y Q k ≤
      condH Q (past k X Y) (block k D ∘ X):=by
  let P:=past k X Y
  let A:=block k D ∘ X
  let B:=block k D ∘ Y
  have h1:SameInfo (past (k+D) X Y) (pair P (pair A B)):=by
    intro u v
    simp only [P,A,B,past,pair,Prod.mk.injEq,Function.comp_apply,zcu]
    exact and_and_and_comm
  have h2:SameInfo (low (k+D) ∘ Y) (pair (low k ∘ Y) B) :=
    fun u v => by simp only [pair,Function.comp_apply,Prod.mk.injEq,zcu,B]
  have he:=zcb hQ B (P:=P) (A:=low k ∘ Y)
    (fun u v h => congrArg Prod.snd h)
  rw [zZ hQ (low k ∘ Y) B,← h2.H_eq] at he
  have ht:=zfr hQ P A B
  rw [zZ hQ P (pair A B),← h1.H_eq] at ht
  unfold zS
  change _≤ condH Q P A
  change H Q (past (k+D) X Y)-H Q (low (k+D) ∘ Y) -
    (H Q P-H Q (low k ∘ Y))≤_
  linarith only [he,ht]
lemma zhj (hQ:Law Q) (k D:ℕ) :
    zS Y X Q (k+D)-zS Y X Q k ≤
      condH Q (past k X Y) (block k D ∘ Y):=by
  refine (zhi Y X hQ k D).trans (zcb hQ _ ?_)
  intro u v h
  simp only [past,pair,Prod.mk.injEq] at h ⊢
  exact h.symm
def logMass (Q:Ω→ℝ) (a:ZMod (p^m)→ℝ) (k:ℕ):ℝ :=
  ∑ v,Q v*log (push (low k) a (low k (X v)))
lemma zmV (hQ:Law Q) (ha:Law a) (hs:Dominated (push X Q) a) (k D:ℕ) :
    (∑ s,push (past k X Y) Q s * ∑ x,cond Q (past k X Y) (block k D ∘ X) s x *
        log (cond a (low k) (block k D) s.1 x)) =
      logMass X Q a (k+D)-logMass X Q a k:=by
  rw [zfs hQ (past k X Y) (block k D ∘ X) (fun s x => log (cond a (low k) (block k D) s.1 x)),
      logMass,logMass,← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  rcases (hQ.nonneg v).eq_or_lt with hv | hv
  · simp [← hv]
  have hx:=hs _ (zak hQ X hv)
  have he:SameInfo (low (k+D):ZMod (p^m)→_) (pair (low k) (block k D)) :=
    fun u w => by simp only [pair,Prod.mk.injEq,zcu]
  change Q v*log (push (pair (low k) (block k D)) a (pair (low k) (block k D) (X v))
      / push (low k) a (low k (X v)))=_
  rw [Real.log_div (zak ha _ hx).ne' (zak ha _ hx).ne',mul_sub,he.mass]
lemma zhv (hQ:Law Q) (ha:Law a) (hs:Dominated (push X Q) a)
    (k D:ℕ) {s:ZMod (p^k) × ZMod (p^k)} (h:0< push (past k X Y) Q s) :
    0< push (low k) a s.1∧ Dominated (cond Q (past k X Y) (block k D ∘ X) s)
      (cond a (low k) (block k D) s.1):=by
  constructor
  · obtain ⟨v,rfl,hv⟩:=(zhn hQ _ _).mp h
    exact zak ha _ (hs _ (zak hQ X hv))
  · intro x hx
    obtain ⟨v,rfl,rfl,hv⟩:=(zjY hQ _ _ _ _).mp hx
    exact zfq ha _ _ (hs _ (zak hQ X hv))
def potential (Q:Ω→ℝ) (a:ZMod (p^m)→ℝ) (q:ℝ) (k:ℕ):ℝ :=
  zS X Y Q k+q*logMass X Q a k
def score (Q:Ω→ℝ) (a:ZMod (p^m)→ℝ) (q:ℝ) (k D:ℕ)
    (s:ZMod (p^k) × ZMod (p^k)):ℝ :=
  let b:=cond Q (past k X Y) (block k D ∘ X) s
  ent b+q * ∑ x,b x*log (cond a (low k) (block k D) s.1 x)
lemma zcD (hQ:Law Q) (ha:Law a) (hs:Dominated (push X Q) a)
    (q:ℝ) (k D:ℕ) :
    potential X Y Q a q (k+D)-potential X Y Q a q k ≤
      ∑ s,push (past k X Y) Q s*score X Y Q a q k D s:=by
  have h1:=zhi X Y hQ k D
  have h2:=zmV X Y hQ ha hs k D
  unfold condH at h1
  simp only [potential,score,mul_add,sum_add_distrib]
  have hr (u v:ℝ):u*(q*v)= q*(u*v):=mul_left_comm _ _ _
  simp only [hr,← mul_sum]
  linarith only [h1,congrArg (fun r:ℝ => q*r) h2]
def info (Q:Ω→ℝ) (k:ℕ):ℝ :=
  mi (push (past k X Y) Q)+mi (push (past k (fun v => X v+Y v) Y) Q)
def blockInfo (Q:Ω→ℝ) (k D:ℕ) (s:ZMod (p^k) × ZMod (p^k)):ℝ :=
  let J:=cond Q (past k X Y) (current k D X Y) s
  mi J+mi (shear J)
lemma zgB (hQ:Law Q) {k D:ℕ} (h:k+D≤ m) :
    (∑ s,push (past k X Y) Q s*blockInfo X Y Q k D s) ≤
      info X Y Q (k+D)-info X Y Q k:=by
  have h1:=zln hQ X Y (Nat.le_add_right k D)
  have h2:=zra hQ X Y (Nat.le_add_right k D) h
  rw [Nat.add_sub_cancel_left] at h1 h2
  simp only [blockInfo,mul_add,sum_add_distrib,info]
  linarith only [h1,h2]
lemma zmj (hQ:Law Q) (k:ℕ):0≤ info X Y Q k :=
  add_nonneg (zL (hQ.push _)) (zL (hQ.push _))
lemma zgA (hQ:Law Q) {k l:ℕ} (hk:k≤ l) (hl:l≤ m) :
    info X Y Q k≤ info X Y Q l:=by
  obtain ⟨D,rfl⟩:=Nat.exists_eq_add_of_le hk
  rw [← sub_nonneg]
  refine le_trans (sum_nonneg ?_) (zgB X Y hQ hl)
  intro s _
  rcases ((hQ.push (past k X Y)).nonneg s).eq_or_lt with hp | hp
  · simp [← hp]
  have hj:=hQ.cond _ (current k D X Y) hp
  exact mul_nonneg hp.le (add_nonneg (zL hj) (zL hj.shear))
lemma zec (hQ:Law Q):zS X Y Q 0=0:=by
  have:Subsingleton (ZMod (p^0)):=by rw [pow_zero]; infer_instance
  rw [zS,zeQ hQ,zeQ hQ,sub_zero]
lemma zoE (hQ:Law Q) (ha:Law a) (q:ℝ):potential X Y Q a q 0=0:=by
  have:Subsingleton (ZMod (p^0)):=by rw [pow_zero]; infer_instance
  have he:logMass X Q a 0=0:=by
    apply sum_eq_zero
    intro v _
    rw [zho ha,log_one,mul_zero]
  rw [potential,zec X Y hQ,he,mul_zero,zero_add]
lemma zhh (Q:Ω→ℝ) :
    zS X Y Q m= H Q (pair X Y)-H Q Y:=by
  have he: (low m:ZMod (p^m)→ ZMod (p^m))= id:=funext zdL
  simp only [zS,past,he,Function.id_comp]
lemma zmi (Q:Ω→ℝ) :
    info X Y Q m= mi (push (pair X Y) Q)+mi (push (pair (fun v => X v+Y v) Y) Q):=by
  have he: (low m:ZMod (p^m)→ ZMod (p^m))= id:=funext zdL
  simp only [info,past,he,Function.id_comp]
lemma zoD (hQ:Law Q) (ha:Law a) (hs:Dominated (push X Q) a) (q:ℝ) :
    potential X Y Q a q m= log (zh q a)-kl (push X Q) (tilt q a) -
      mi (push (pair X Y) Q):=by
  have he: (low m:ZMod (p^m)→ ZMod (p^m))= id:=funext zdL
  rw [potential,zhh,zdO hQ,← zhG ha (hQ.push X) hs,
      logMass,he,zeg,zei X Q (fun x => log (a x))]
  simp only [id_eq,H]
  ring
end ModBlock
end zc
end
noncomputable section
namespace zc.ModBlock
open Finset Real
variable {p D m:ℕ} [Fact p.Prime] {q β δ d t:ℝ}
section
variable {Ω:Type*} [Fintype Ω] {Q:Ω→ℝ} {a:ZMod (p^m)→ℝ}
    (X Y:Ω→ ZMod (p^m))
end
lemma zhR (f:ℕ→ℝ) (n D:ℕ) :
    ∑ i∈ range n,(f (i+D)-f i) =
      ∑ i∈ range D,(f (n+i)-f i):=by
  have ha:=sum_range_add f n D
  have hb:=sum_range_add f D n
  rw [Nat.add_comm D n] at hb
  rw [sum_sub_distrib,sum_sub_distrib]
  have he : ∑ i∈ range n,f (i+D) = ∑ i∈ range n,f (D+i) :=
    sum_congr rfl (by intro i _; rw [Nat.add_comm])
  linarith only [ha,hb,he]
lemma zqG (f:ℕ→ℝ) (n D:ℕ) (h:∀ k≤ n+D,0≤ f k∧ f k≤ f (n+D)) :
    ∑ i∈ range n,(f (i+D)-f i)≤ D*f (n+D):=by
  rw [zhR]
  have hh: (∑ i∈ range D,(f (n+i)-f i)) ≤ ∑ _i∈ range D,f (n+D):=by
    apply sum_le_sum
    intro i hi
    have hi':=mem_range.mp hi
    exact (sub_le_self _ (h i (by omega)).1).trans (h (n+i) (by omega)).2
  simpa only [sum_const,card_range,nsmul_eq_mul] using hh
section
variable {Ω:Type*} [Fintype Ω] {Q:Ω→ℝ} {a:ZMod (p^m)→ℝ}
    (X Y:Ω→ ZMod (p^m))
end
end zc.ModBlock
end
noncomputable section
namespace zc
open Finset Real
variable {G:Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
omit [AddCommGroup G] in
lemma zeh (Q:G × G→ℝ):push (pair Prod.fst Prod.snd) Q= Q :=
  zeg Q
lemma zoZ (Q:G × G→ℝ) :
    push (pair (fun z:G × G => z.1+z.2) Prod.snd) Q= shear Q:=by
  funext z
  obtain ⟨x,y⟩:=z
  unfold push
  rw [sum_eq_single (x-y,y)]
  · simp [pair,shear]
  · rintro ⟨u,v⟩ _ hn
    by_cases h:v= y
    · subst v
      simp [pair,show u+y≠x from mt eq_sub_iff_add_eq.mpr
        (fun h => hn (Prod.ext h rfl))]
    · simp [pair,h]
  · simp
omit [AddCommGroup G] in
lemma zef (Q:G × G→ℝ):push Prod.fst Q= left Q:=by
  rw [← zcp (Y:=Prod.snd)]
  exact congrArg left (zeg Q)
omit [DecidableEq G] in
lemma zlQ {a b:G→ℝ} {q:ℝ} (ha:Law a) (hb:Law b) (hq:1< q) :
    let Q:=gibbs q a b
    Dominated (left Q) a∧ log (zh q (convolve a b)) ≤
      log (zh q a)-kl (left Q) (tilt q a)-mi Q:=by
  have hQ:=zbc ha hb hq
  obtain ⟨hl,hr⟩:=zdu ha hb hq
  constructor
  · intro x hx
    rcases (ha.nonneg x).eq_or_lt with h | h
    · have he:=hl x hx
      simp [tilt,← h,Real.zero_rpow (by linarith:q≠0)] at he
    exact h
  · have he:=zdt ha hb hq
    rw [Real.log_div (zG ha q).ne' (zG (ha.convolve hb) q).ne'] at he
    have h1:=mul_nonneg (zero_lt_one.trans hq).le (zaj hQ.right hb hr).1
    have h2:=mul_nonneg (sub_nonneg.mpr hq.le) (zL hQ.shear)
    linarith only [he,h1,h2]
namespace ModBlock
variable {p D m:ℕ} [Fact p.Prime] {q β δ d t σ ω:ℝ}
    {a b:ZMod (p^m)→ℝ}
end ModBlock
end zc
end
noncomputable section
namespace zc
open Finset Real
variable {ι α:Type*} [Fintype ι] [Fintype α] {q:ℝ}
lemma znC {a:α→ℝ} (ha:Law a) (hq:1< q)
    {w:ι→ℝ} (hw:Law w) (e:ι→ Equiv.Perm α) :
    zh q (fun x => ∑ i,w i*a (e i x))≤ zh q a:=by
  have ht (x:α): (∑ i,w i*a (e i x))^q ≤ ∑ i,w i*a (e i x)^q:=by
    exact (convexOn_rpow hq.le).map_sum_le (t:=univ) (w:=w)
      (p:=fun i => a (e i x)) (fun i _ => hw.nonneg i) hw.total (fun _ _ => ha.nonneg _)
  refine (sum_le_sum (s:=univ) (fun x _ => ht x)).trans_eq ?_
  rw [sum_comm]
  have he (i:ι) : ∑ x,w i*a (e i x)^q= w i*zh q a:=by
    rw [← mul_sum]
    exact congrArg (w i * ·) (Equiv.sum_comp (e i) (fun x => a x^q))
  simp only [he,← sum_mul,hw.total,one_mul]
namespace ModBlock
variable {p:ℕ} [Fact p.Prime]
end ModBlock
end zc
end
noncomputable section
namespace za.zf
abbrev Word:=List Bool
def ones:Word→ℕ
  | [] => 0
  | false :: u => ones u
  | true :: u => ones u+1
def zac:Word→ℤ
  | [] => 0
  | false :: u => zac u
  | true :: u => 2^u.length+3*zac u
def hit (j:ℕ) (x:ℤ) (u:Word):Prop :=
  (3:ℤ)^j∣2^u.length*x-zac u
instance (j:ℕ) (x:ℤ) (u:Word):Decidable (hit j x u):=by
  unfold hit
  infer_instance
lemma zbH (u v:Word):ones (u ++ v)= ones u+ones v:=by
  induction u with
  | nil => simp [ones]
  | cons b u ih => cases b <;> simp [ones,ih,Nat.add_right_comm]
def score (j:ℕ) (x:ℤ) (u:Word):ℝ :=
  if j< ones u then
    (if hit (j+1) x u then (3:ℝ)^(j+1) else 0) -
    (if hit j x u then (3:ℝ)^j else 0)
  else 0
def avg:ℕ→(Word→ℝ)→ℝ
  | 0,f => f []
  | k+1,f => 3/4*avg k (fun w => f (false :: w)) +
              1/4*avg k (fun w => f (true :: w))
lemma ziR (k:ℕ) (a:ℝ):avg k (fun _ => a)= a:=by
  induction k with
  | zero => rfl
  | succ k ih => rw [avg,ih]; ring
end za.zf
end
noncomputable section
namespace zc.Cover
open Real
abbrev Plan:=List (ℕ × ℕ)
def Legal (ok:ℕ→ℕ→ Prop) (H:ℕ):ℕ→ℕ→ Plan→ Prop
  | a,b,[] => a≤ b
  | a,b,(l,r) :: xs =>
    a≤ l∧ l< r∧ H≤ r-l∧ ok l r∧ Legal ok H r b xs
def zt:Plan→ℕ
  | [] => 0
  | (l,r) :: xs => r-l+zt xs
def stop:ℕ→ Plan→ℕ
  | a,[] => a
  | _,(_,r) :: xs => stop r xs
def price (seg gap:ℕ→ℝ):ℕ→ Plan→ℝ
  | _,[] => 0
  | a,(l,r) :: xs => gap (l-a)+seg (r-l)+price seg gap r xs
variable {ok:ℕ→ℕ→ Prop} {a b c H H':ℕ} {xs ys:Plan}
  {seg gap:ℕ→ℝ} {ε:ℝ}
lemma zdF (h:Legal ok H a b xs) :
    a≤ stop a xs∧ stop a xs≤ b∧ zt xs≤ b-a:=by
  induction xs generalizing a with
  | nil => exact ⟨le_rfl,h,Nat.zero_le _⟩
  | cons x xs ih =>
    obtain ⟨l,r⟩:=x
    obtain ⟨hal,hlr,_,_,ht⟩:=h
    obtain ⟨h₁,h₂,h₃⟩:=ih ht
    rw [stop,zt]
    omega
lemma zmI (h:Legal ok H' a b xs) (hh:H≤ H') (hbc:b≤ c) :
    Legal ok H a c xs:=by
  induction xs generalizing a with
  | nil => exact le_trans (show a≤ b from h) hbc
  | cons x xs ih =>
    obtain ⟨l,r⟩:=x
    obtain ⟨hal,hlr,hlen,hok,ht⟩:=h
    exact ⟨hal,hlr,hh.trans hlen,hok,ih ht⟩
lemma zmH (hu:Legal ok H a b xs) (hv:Legal ok H b c ys) :
    Legal ok H a c (xs ++ ys):=by
  induction xs generalizing a with
  | nil =>
    have hab:a≤ b:=hu
    cases ys with
    | nil => exact hab.trans (show b≤ c from hv)
    | cons y ys =>
      obtain ⟨l,r⟩:=y
      obtain ⟨h,ht⟩:=hv
      exact ⟨hab.trans h,ht⟩
  | cons x xs ih =>
    obtain ⟨l,r⟩:=x
    obtain ⟨hal,hlr,hlen,hok,ht⟩:=hu
    exact ⟨hal,hlr,hlen,hok,ih ht⟩
lemma zkm (xs ys:Plan):zt (xs ++ ys)= zt xs+zt ys:=by
  induction xs with
  | nil => simp [zt]
  | cons x xs ih =>
    obtain ⟨l,r⟩:=x
    simp only [List.cons_append,zt,ih,add_assoc]
lemma zoI (seg gap:ℕ→ℝ) (a:ℕ) (xs ys:Plan) :
    price seg gap a (xs ++ ys)= price seg gap a xs+price seg gap (stop a xs) ys:=by
  induction xs generalizing a with
  | nil => simp [stop,price]
  | cons x xs ih =>
    obtain ⟨l,r⟩:=x
    simp only [List.cons_append,price,stop,ih,add_assoc]
def Allowed (ok:ℕ→ℕ→ Prop) (seg gap:ℕ→ℝ) (ε:ℝ) (H a b:ℕ) (xs:Plan) :
    Prop:=Legal ok H a b xs∧ price seg gap a xs≤ε*zt xs
def best (ok:ℕ→ℕ→ Prop) (seg gap:ℕ→ℝ) (ε:ℝ) (H a b:ℕ):ℕ:=by
  classical
  exact Nat.findGreatest (fun n => ∃ xs,Allowed ok seg gap ε H a b xs∧ zt xs= n) (b-a)
lemma zjf (ok:ℕ→ℕ→ Prop) (seg gap:ℕ→ℝ) (ε:ℝ) (H:ℕ)
    (hab:a≤ b):∃ xs,Allowed ok seg gap ε H a b xs ∧
      zt xs= best ok seg gap ε H a b:=by
  classical
  unfold best
  exact Nat.findGreatest_spec
    (P:=fun n => ∃ xs,Allowed ok seg gap ε H a b xs∧ zt xs= n)
    (Nat.zero_le _) ⟨[],⟨hab,by simp [price,zt]⟩,rfl⟩
lemma zgF (h:Allowed ok seg gap ε H a b xs) :
    zt xs≤ best ok seg gap ε H a b:=by
  classical
  unfold best
  exact Nat.le_findGreatest (zdF h.1).2.2 ⟨xs,h,rfl⟩
def logGap (g:ℕ):ℝ:=log (1+(g:ℝ))
def logSegment (B:ℕ):ℝ:=1+log (1+(B:ℝ))
def S (ok:ℕ→ℕ→ Prop) (ε:ℝ) (H a b:ℕ):ℕ:=best ok logSegment logGap ε H a b
def high (d:ℕ) (R:ℕ→ℕ) (l r:ℕ):Prop :=
  d∣ l∧ d∣ r∧13*(r-l)≤50*(R r-R l)
end zc.Cover
end
noncomputable section
namespace za.zf
open Finset Real zc.Cover
def token (i:ℕ):=exp (-4*logGap i)
lemma zrl (i:ℕ):0< token i:=exp_pos _
lemma zrm (i:ℕ) :
    token i≤2/(1+(i:ℝ))-2/(1+((i+1:ℕ):ℝ)):=by
  have h:0<1+(i:ℝ):=by positivity
  have hl:=log_nonneg (show (1:ℝ)≤1+(i:ℝ) by simp)
  unfold token logGap
  refine (exp_le_exp.mpr (show-4*log (1+(i:ℝ)) ≤ -(2*log (1+(i:ℝ))) by linarith)).trans ?_
  rw [Real.exp_neg,two_mul,exp_add,exp_log h]
  push_cast
  have hp:0<1+((i:ℝ)+1):=by positivity
  field_simp
  nlinarith [Nat.cast_nonneg (α:=ℝ) i]
lemma zrn (n:ℕ) : ∑ i∈ range n,token i≤2:=by
  refine (sum_le_sum (s:=range n) (fun i _ => zrm i)).trans ?_
  rw [sum_range_sub' (fun i => 2/(1+(i:ℝ)))]
  norm_num
  positivity
lemma zab:exp (-4)≤1/16:=by
  have h: (2:ℝ)≤ exp 1:=by linarith [add_one_le_exp 1]
  have hp:=pow_le_pow_left₀ (by norm_num) h 4
  rw [← exp_nat_mul] at hp
  norm_num at hp
  rw [Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) hp
end za.zf
end
noncomputable section
open Real
def ordQ:ℝ:=(Real.sqrt 21-3)/2
def ordP:ℝ:=ordQ*(ordQ/3)
lemma zbg:791/1000< ordQ∧ ordQ<792/1000:=by
  unfold ordQ
  have h:=Real.sq_sqrt (by norm_num: (0:ℝ)≤21)
  constructor <;> nlinarith [Real.sqrt_nonneg 21]
lemma zy:0< ordQ:=by linarith [zbg.1]
lemma zbf:0< ordP:=by unfold ordP; have:=zy; positivity
lemma zaG:ordQ+ordP=1:=by
  unfold ordP ordQ
  nlinarith [Real.sq_sqrt (by norm_num: (0:ℝ)≤21)]
lemma zdT:ordQ≤1:=by linarith [zaG,zbf]
lemma zdS:ordP≤1/4:=by linarith [zaG,zbg.1]
namespace za.zf
def trial:ℕ→(Word→ℝ)→ℝ
  | 0,f => f []
  | k+1,f => ordQ*trial k (fun w => f (false :: w)) +
              ordP*trial k (fun w => f (true :: w))
lemma zeK (k:ℕ) (a:ℝ):trial k (fun _ => a)= a:=by
  induction k with
  | zero => rfl
  | succ k ih => rw [trial,ih,← add_mul,zaG,one_mul]
lemma zig (k:ℕ) (a:ℝ) (f:Word→ℝ) :
    trial k (fun w => a*f w)= a*trial k f:=by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [trial,ih,ih,trial]; ring
end za.zf
end
noncomputable section
namespace za.zf
open Finset Real zc.Cover
open scoped Classical
lemma zif (k:ℕ) (f g:Word→ℝ) :
    trial k (fun w => f w+g w)= trial k f+trial k g:=by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => rw [trial,ih,ih,trial,trial]; ring
lemma zrx {ι:Type} (k:ℕ) (s:Finset ι) (f:ι→ Word→ℝ) :
    trial k (fun w => ∑ i∈ s,f i w) = ∑ i∈ s,trial k (f i):=by
  induction s using Finset.induction_on with
  | empty => simp [zeK]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [zif,ih]
def bad (d:ℕ) (w:Word):ℕ→ℕ→ Prop :=
  high d (fun i => ones (w.take i))
def cover (d H N:ℕ) (ε:ℝ) (w:Word):ℝ :=
  S (bad d w) ε H 0 N
def mark (p:Prop):ℝ:=if p then 1 else 0
lemma znk (p:Prop):0≤ mark p:=by
  unfold mark
  split <;> norm_num
end za.zf
end
noncomputable section
namespace za.zf
open Finset Filter Real zc.Cover
def sizeLog (d j h:ℕ):ℝ :=
  log (2+((j+2:ℕ):ℝ)+(((h+1)*d:ℕ):ℝ))
def decay (d:ℕ) (c:ℝ) (p:ℕ × ℕ) :=
  exp (-c*(sizeLog d p.1 p.2)^2)
end za.zf
end
noncomputable section
namespace za.zf
open Finset Real zc.Cover
open scoped Classical
def flag (d j h:ℕ) (x:ℤ) (w:Word):ℝ :=
  if ones (w.take (h*d))≤ j then score j x w else 0
end za.zf
end
noncomputable section
namespace za.zf
open Real zc.Cover
open scoped Classical
lemma zrw (k:ℕ) {f g:Word→ℝ} (he:∀ w,w.length= k→ f w= g w) :
    trial k f= trial k g:=by
  induction k generalizing f g with
  | zero => exact he [] rfl
  | succ k ih =>
    rw [trial,trial]
    congr 2
    · exact ih (fun w hw => he (false::w) (by simp [hw]))
    · exact ih (fun w hw => he (true::w) (by simp [hw]))
end za.zf
end
noncomputable section
namespace za.zf
open zc.Cover
def zaf (d N:ℕ) (u v:Word):Prop :=
  ∀ i:ℕ,i≤ N→ d∣ i→ ones (u.take i)= ones (v.take i)
variable {d N M a H:ℕ} {u v:Word}
lemma zrH (h:zaf d N u v):zaf d N v u :=
  fun i hi hdi => (h i hi hdi).symm
lemma ziW (h:zaf d N u v) {l r:ℕ} (hlr:l≤ r) (hr:r≤ N) :
    bad d u l r↔ bad d v l r:=by
  simp only [bad,high]
  constructor
  · rintro ⟨hl,hd,hb⟩
    refine ⟨hl,hd,?_⟩
    rwa [← h r hr hd,← h l (hlr.trans hr) hl]
  · rintro ⟨hl,hd,hb⟩
    refine ⟨hl,hd,?_⟩
    rwa [h r hr hd,h l (hlr.trans hr) hl]
lemma zmJ (h:zaf d N u v) {xs:Plan} (hu:Legal (bad d u) H a N xs) :
    Legal (bad d v) H a N xs:=by
  induction xs generalizing a with
  | nil => exact hu
  | cons y xs ih =>
    obtain ⟨l,r⟩:=y
    obtain ⟨ha,hl,hs,hb,ht⟩:=hu
    have hr:=(zdF ht).1.trans (zdF ht).2.1
    exact ⟨ha,hl,hs,(ziW h hl.le hr).mp hb,ih ht⟩
lemma zfB (h:zaf d N u v) (H:ℕ) (ε:ℝ) :
    cover d H N ε u≤ cover d H N ε v:=by
  obtain ⟨xs,⟨hl,hp⟩,he⟩:=zjf (bad d u) logSegment logGap ε H (Nat.zero_le N)
  unfold cover S
  apply Nat.cast_le.mpr
  rw [← he]
  exact zgF ⟨zmJ h hl,hp⟩
lemma zkl (h:zaf d N u v) (H:ℕ) (ε:ℝ) :
    cover d H N ε u= cover d H N ε v :=
  le_antisymm (zfB h H ε) (zfB (zrH h) H ε)
end za.zf
end
noncomputable section
namespace za.zw
open za.zf Finset Real
open scoped Classical
def words:ℕ→ Finset Word
  | 0 => {[]}
  | n+1 => ((words n).image (fun w => false::w)) ∪ ((words n).image (fun w => true::w))
lemma ziq {w:Word} {n:ℕ}:w∈ words n↔ w.length= n:=by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w =>
      cases b <;> simp [words,ih]
end za.zw
end
noncomputable section
namespace za.Prefix
open Finset Complex
open scoped Real
variable {N:ℕ} [NeZero N]
def phase (a:ZMod N):ℂ:=exp (a.val*(2*π*I)/N)
omit [NeZero N] in
lemma zaH:phase (0:ZMod N)=1:=by simp [phase]
lemma zoz (k:ℕ):phase (k:ZMod N)= exp (k*(2*π*I)/N):=by
  have hn: (N:ℂ)≠0:=by exact_mod_cast NeZero.ne N
  have he: ((k % N:ℕ):ℂ)+N*((k/N:ℕ):ℂ)=(k:ℂ):=by
    exact_mod_cast Nat.mod_add_div k N
  have h: (k:ℂ)*(2*π*I)/N =
      (k % N:ℕ)*(2*π*I)/N+(k/N:ℕ)*(2*π*I):=by
    field_simp
    linear_combination-he
  rw [phase,ZMod.val_natCast,h,exp_add,exp_nat_mul_two_pi_mul_I,mul_one]
lemma zaW (a b:ZMod N):phase (a+b)= phase a*phase b:=by
  calc
    _= phase ((a.val+b.val:ℕ):ZMod N):=by
      rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    _=_:=by
      rw [zoz,Nat.cast_add,add_mul,add_div,exp_add]
      rfl
lemma zhe (a:ZMod N) (k:ℕ):phase ((k:ZMod N)*a)=(phase a)^k:=by
  induction k with
  | zero => simp [zaH]
  | succ k ih => rw [Nat.cast_succ,add_mul,one_mul,zaW,ih,pow_succ]
omit [NeZero N] in
lemma zbi (a:ZMod N) : ‖phase a‖ = 1:=by
  have h: ((a.val*(2*π*I)/N):ℂ) =
      (((a.val:ℝ)*(2*π)/N:ℝ):ℂ)*I:=by
    push_cast
    ring
  rw [phase,h,norm_exp_ofReal_mul_I]
lemma zot (a:ZMod N):phase a=1↔ a=0:=by
  constructor
  · intro h
    have hn: (N:ℂ)≠0:=by exact_mod_cast NeZero.ne N
    have ht: (2*π*I:ℂ)≠0:=mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    obtain ⟨k,hk⟩:=exp_eq_one_iff.mp h
    have hk': (a.val:ℂ)=(N:ℂ)*k:=by
      apply mul_right_cancel₀ ht
      rw [(div_eq_iff hn).mp hk]
      ring
    have hi: (a.val:ℤ)=(N:ℤ)*k:=by exact_mod_cast hk'
    have hz: (a.val:ZMod N)=0:=by
      rw [ZMod.natCast_eq_zero_iff]
      exact_mod_cast (show (N:ℤ)∣(a.val:ℤ) from ⟨k,hi⟩)
    rwa [ZMod.natCast_zmod_val] at hz
  · rintro rfl
    exact zaH
lemma zfh (a:ZMod N) (m:ℕ) (hm: (m:ZMod N)*a=0) :
    ∑ q∈ range m,phase ((q:ZMod N)*a)= if a=0 then (m:ℂ) else 0:=by
  split
  next h => simp [h,zaH]
  next h =>
    simp only [zhe]
    have h1:phase a^m=1:=by rw [← zhe,hm,zaH]
    have hg:=geom_sum_mul (phase a) m
    rw [h1,sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr ((zot a).not.mpr h))
end za.Prefix
end
noncomputable section
namespace za.Prefix
open Finset
abbrev G (r s:ℕ):=ZMod (3^r*3^s)
variable {N r s:ℕ}
def advance (T r:ℕ) (v:ZMod N):ZMod N :=
  ((2:ZMod N)^T)⁻¹*((3:ZMod N)^r*v)
lemma zeL (T r s:ℕ) :
    (2:G r s)^T*((2:G r s)^T)⁻¹=1:=by
  have h:Nat.Coprime (2^T) (3^r*3^s):=by
    rw [← pow_add]
    exact Nat.Coprime.pow _ _ (by decide:Nat.Coprime 2 3)
  simpa using ZMod.coe_mul_inv_eq_one (2^T) h
lemma zcW (T:ℕ) (v a:G r s) :
    advance T r v= advance T r a↔(3:G r s)^r*(v-a)=0:=by
  unfold advance
  rw [mul_sub,sub_eq_zero]
  constructor
  · intro h
    have h':=congrArg (fun z => (2:G r s)^T*z) h
    have he (x:G r s): (2:G r s)^T*(((2:G r s)^T)⁻¹*x)= x:=by
      rw [← mul_assoc,zeL,one_mul]
    rwa [he,he] at h'
  · exact fun h => by rw [h]
lemma zmy {M K:ℕ} [NeZero M] [NeZero K] (z:ZMod (M*K)) :
    (M:ZMod (M*K))*z=0↔ K∣ z.val:=by
  have he: (M:ZMod (M*K))*z=((M*z.val:ℕ):ZMod (M*K)):=by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val]
  rw [he,ZMod.natCast_eq_zero_iff]
  exact Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero (NeZero.ne M))
lemma zeW (v a:G r s) :
    (3:G r s)^s*(v-a)=0↔ v.val ≡ a.val [MOD 3^r]:=by
  have h (x:G r s): (3:G r s)^s*x=((x.val*3^s:ℕ):G r s):=by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
  rw [mul_sub,sub_eq_zero,h v,h a,ZMod.natCast_eq_natCast_iff]
  exact Nat.ModEq.mul_right_cancel_iff' (by positivity)
def liftAt (a:G r s) (q:ℕ):G r s:=a+3^s*(q:G r s)
lemma zir (r s:ℕ): (3:G r s)^r*3^s=0:=by
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (3^r*3^s)
lemma ziu (T:ℕ) (a:G r s) (q:ℕ) :
    advance T r (liftAt a q)= advance T r a:=by
  rw [zcW,liftAt,add_sub_cancel_left,← mul_assoc,zir,zero_mul]
lemma zmQ (a:G r s) {q j:ℕ} (hq:q<3^r) (hj:j<3^r)
    (he:liftAt a q= liftAt a j):q= j:=by
  have hi: ((q*3^s:ℕ):G r s)=((j*3^s:ℕ):G r s):=by
    simp only [liftAt,add_right_inj] at he
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm,he,mul_comm]
  have hh:=(ZMod.natCast_eq_natCast_iff ..).mp hi
  exact (Nat.ModEq.mul_right_cancel' (by positivity) hh).eq_of_lt_of_lt hq hj
lemma zmS (T:ℕ) (a v:G r s) (hv:advance T r v= advance T r a) :
    ∃ q<3^r,liftAt a q= v:=by
  have h: ((3^r:ℕ):G r s)*(v-a)=0:=by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact (zcW T v a).mp hv
  obtain ⟨q,hq⟩:=(zmy (v-a)).mp h
  have hlt:3^s*q<3^s*3^r:=by
    rw [← hq,mul_comm (3^s)]
    exact ZMod.val_lt _
  refine ⟨q,Nat.lt_of_mul_lt_mul_left hlt,?_⟩
  have he:=ZMod.natCast_zmod_val (v-a)
  rw [hq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at he
  rw [liftAt,he,add_sub_cancel]
def fiberAt (T:ℕ) (a:G r s):Finset (G r s) :=
  univ.filter (fun v => advance T r v= advance T r a)
lemma zle {E:Type*} [AddCommMonoid E] (T:ℕ) (a:G r s) (F:G r s→ E) :
    ∑ v∈ fiberAt T a,F v = ∑ q∈ range (3^r),F (liftAt a q):=by
  symm
  refine sum_bij (fun q _ => liftAt a q) ?_ ?_ ?_ (by intros; rfl)
  · exact fun q _ => mem_filter.mpr ⟨mem_univ _,ziu T a q⟩
  · exact fun _ hi _ hj he => zmQ a (mem_range.mp hi) (mem_range.mp hj) he
  · intro v hv
    obtain ⟨q,hq,hv'⟩:=zmS T a v (mem_filter.mp hv).2
    exact ⟨q,mem_range.mpr hq,hv'⟩
end za.Prefix
end
noncomputable section
namespace za.Prefix
open Finset
variable {r s:ℕ} {A:Type*}
lemma zfx (T:ℕ) (a Y x:G r s) :
    ∑ v∈ fiberAt T a,phase (v*(Y-x)) =
    if Y.val ≡ x.val [MOD 3^r] then ((3^r:ℕ):ℂ)*phase (a*(Y-x)) else 0:=by
  let z:G r s:=3^s*(Y-x)
  have hz: ((3^r:ℕ):G r s)*z=0:=by
    unfold z
    rw [Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,zir,zero_mul]
  have hh (q:ℕ):phase (liftAt a q*(Y-x)) =
      phase ((q:G r s)*z)*phase (a*(Y-x)):=by
    rw [← zaW]
    unfold liftAt z
    congr 1
    ring
  rw [zle]
  simp only [hh,← sum_mul]
  rw [zfh z _ hz,ite_mul,zero_mul]
  simp only [z,zeW]
end za.Prefix
end
noncomputable section
namespace za.Prefix
open Finset
variable {r s:ℕ} {A:Type*}
def bit:Bool→ℕ
  | false => 0
  | true => 1
def output {N:ℕ}:List Bool→ ZMod N
  | [] => 0
  | b :: bs => 2⁻¹*((bit b:ZMod N)+3^(bit b)*output bs)
lemma zjF (r s:ℕ) (a:Bool) (bs:List Bool) :
    2*(output (a::bs):G r s)=(bit a:G r s)+3^(bit a)*output bs:=by
  have h: (2:G r s)*2⁻¹=1:=by simpa using zeL 1 r s
  rw [output,← mul_assoc,h,one_mul]
end za.Prefix
end
noncomputable section
namespace za.zw
open za.zf za.Prefix Finset
open scoped Classical
lemma zjG (r s:ℕ) (w:Word) :
    (2:G r s)^w.length*output w=(zac w:G r s):=by
  induction w with
  | nil => simp [output,zac]
  | cons b w ih =>
    rw [List.length_cons,pow_succ (2:G r s),mul_assoc,zjF]
    cases b <;> simp [bit,zac] <;> rw [← ih]
    ring
lemma cleared (r s:ℕ) (x:ℤ) (w:Word) :
    (2:G r s)^w.length*(output w-(x:G r s)) =
      ((zac w-2^w.length*x:ℤ):G r s):=by
  rw [mul_sub,zjG]
  push_cast
  rfl
lemma zfg (r s t:ℕ) (z:G r s) :
    (2:G r s)^t*z=0↔ z=0:=by
  constructor
  · intro h
    have hu:=zeL t r s
    rw [mul_comm] at hu
    exact (show z=((2:G r s)^t)⁻¹*(2^t*z) by rw [← mul_assoc,hu,one_mul]).trans
      (by rw [h,mul_zero])
  · intro h
    rw [h,mul_zero]
lemma zro (j:ℕ) (x:ℤ) (w:Word) :
    (output w:G j 1)-x=0↔ hit (j+1) x w:=by
  rw [← zfg j 1 w.length,cleared,ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold hit
  rw [← neg_sub (2^w.length*x) (zac w),dvd_neg,pow_succ (3:ℤ)]
  push_cast
  simp
lemma zoj (j:ℕ) (x:ℤ) (w:Word) :
    (output w:G j 1).val ≡ (x:G j 1).val [MOD 3^j]↔ hit j x w:=by
  rw [← zeW,← zfg j 1 w.length,mul_left_comm,cleared]
  have ht: (3:G j 1)^1*((zac w-2^w.length*x:ℤ):G j 1) =
      ((3*(zac w-2^w.length*x):ℤ):G j 1):=by push_cast; simp
  rw [ht,ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hh: ((3^j*3^1:ℕ):ℤ)=3*3^j:=by push_cast; ring
  rw [hh,Int.mul_dvd_mul_iff_left (by decide: (3:ℤ)≠0),
      ← neg_sub (2^w.length*x) (zac w),dvd_neg]
  rfl
lemma zlD {N:ℕ} [NeZero N] (z:ZMod N) :
    ∑ v:ZMod N,phase (v*z)= if z=0 then (N:ℂ) else 0:=by
  have he : ∑ v:ZMod N,phase (v*z) =
      ∑ i∈ range N,phase ((i:ZMod N)*z):=by
    symm
    refine sum_bij (fun i _ => (i:ZMod N)) (fun _ _ => mem_univ _) ?_ ?_ (by intros; rfl)
    · intro i hi k hk h
      exact ((ZMod.natCast_eq_natCast_iff ..).mp h).eq_of_lt_of_lt
        (mem_range.mp hi) (mem_range.mp hk)
    · exact fun v _ => ⟨v.val,mem_range.mpr (ZMod.val_lt v),ZMod.natCast_zmod_val v⟩
  rw [he,zfh z N (by rw [ZMod.natCast_self,zero_mul])]
def primitive (j:ℕ):Finset (G j 1):=univ.filter fun v => (3:G j 1)^j*v≠0
def stopped (d j h:ℕ) (w:Word):Prop :=
  ones (w.take (h*d))≤ j∧ j< ones w
def oscillation (d j h:ℕ) (x:ℤ) (w:Word) (v:G j 1):ℂ :=
  if stopped d j h w then phase (v*(output w-(x:G j 1))) else 0
lemma zgf (d j h:ℕ) (x:ℤ) (w:Word) :
    (flag d j h x w:ℂ) = ∑ v∈ primitive j,oscillation d j h x w v:=by
  by_cases hstop:stopped d j h w
  · have hs: (∑ v∈ primitive j,phase (v*(output w-(x:G j 1)))) =
        (∑ v:G j 1,phase (v*(output w-(x:G j 1)))) -
        ∑ v∈ fiberAt 0 (0:G j 1),phase (v*(output w-(x:G j 1))):=by
      have he:fiberAt 0 (0:G j 1)= univ.filter (fun v => (3:G j 1)^j*v=0):=by
        ext v
        simp only [fiberAt,mem_filter,mem_univ,true_and]
        rw [zcW (r:=j) (s:=1),sub_zero]
      rw [he,eq_sub_iff_add_eq',primitive]
      exact sum_filter_add_sum_filter_not _ _ _
    simp only [oscillation,if_pos hstop]
    rw [hs,zlD,zfx]
    simp only [flag,if_pos hstop.1,score,if_pos hstop.2,zro,zoj,
      zero_mul,zaH,mul_one]
    split_ifs <;> push_cast <;> ring
  · simp only [oscillation,if_neg hstop,sum_const_zero]
    unfold stopped at hstop
    by_cases ha:ones (w.take (h*d))≤ j
    · have hb : ¬j< ones w:=fun h => hstop ⟨ha,h⟩
      simp [flag,score,ha,hb]
    · simp [flag,ha]
end za.zw
end
noncomputable section
namespace za.zw
open za.zf Finset Real
open scoped Classical
def rowMass (t r:ℕ):ℝ:=(Nat.choose t r:ℝ)*ordQ^t*(ordQ/3)^r
lemma zcJ (t r:ℕ) :
    trial t (fun w => mark (ones w= r))= rowMass t r:=by
  induction t generalizing r with
  | zero => cases r <;> simp [trial,mark,ones,rowMass]
  | succ t ih =>
    rw [trial]
    cases r with
    | zero =>
      simp only [ones,Nat.succ_ne_zero,show mark False=0 by simp [mark],zeK,ih]
      simp [rowMass,pow_succ]
      ring
    | succ r =>
      simp only [ones,Nat.succ_inj,ih]
      simp only [rowMass,Nat.choose_succ_succ,Nat.cast_add,pow_succ,ordP]
      ring
end za.zw
end
noncomputable section
namespace za.zw
open za.zf Finset Real
open scoped Classical
def unitMass (n r:ℕ):ℝ:=ordQ^n*(ordQ/3)^r
lemma zih (n:ℕ) (f:Word→ℝ) :
    trial n f = ∑ w∈ words n,unitMass n (ones w)*f w:=by
  induction n generalizing f with
  | zero => simp [trial,words,unitMass,ones]
  | succ n ih =>
    have hh:Disjoint ((words n).image (fun w => false::w))
        ((words n).image (fun w => true::w)):=by
      rw [disjoint_left]
      intro w h₁ h₂
      obtain ⟨v,_,rfl⟩:=mem_image.mp h₁
      simp at h₂
    rw [words,sum_union hh,sum_image (by intro a _ b _ e; simpa using e),
        sum_image (by intro a _ b _ e; simpa using e),trial,ih,ih,mul_sum,mul_sum]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro w _
      rw [ones,unitMass,unitMass,pow_succ]
      ring
    · apply sum_congr rfl
      intro w _
      rw [ones,unitMass,unitMass,pow_succ,pow_succ (ordQ/3),ordP]
      ring
lemma zdR (w:Word):ones w≤ w.length:=by
  induction w with
  | nil => simp [ones]
  | cons b w ih => cases b <;> simp [ones] <;> omega
end za.zw
end
noncomputable section
namespace za.Raw
open za.zf za.zw Finset Real
abbrev zb:=List ℕ
def width (d:ℕ) (c:zb):=c.length*d
def fits (d:ℕ) (c:zb):Prop:=∀ j∈ c,j≤ d
def pay (d:ℕ) (c:zb):ℝ:=(c.map (rowMass d)).prod
def book (d:ℕ):ℕ→ Finset zb
  | 0 => {[]}
  | n+1 => ((range (d+1)) ×ˢ book d n).image (fun p => p.1::p.2)
variable {d n r j:ℕ} {c e:zb}
@[simp] lemma zrN (d:ℕ):width d []=0:=by simp [width]
@[simp] lemma zbr (d j:ℕ) (c:zb) :
    width d (j::c)= d+width d c:=by simp [width,Nat.succ_mul,add_comm]
@[simp] lemma zan (d:ℕ) (c e:zb) :
    width d (c++e)= width d c+width d e:=by simp [width,add_mul]
@[simp] lemma zrW (d:ℕ):pay d []=1:=rfl
@[simp] lemma zdV (d j:ℕ) (c:zb) :
    pay d (j::c)= rowMass d j*pay d c:=rfl
@[simp] lemma zok (d:ℕ) (c e:zb) :
    pay d (c++e)= pay d c*pay d e:=by simp [pay]
@[simp] lemma zge (d:ℕ):fits d []:=by simp [fits]
@[simp] lemma zat:fits d (j::c)↔ j≤ d∧ fits d c:=by simp [fits]
@[simp] lemma zaN:fits d (c++e)↔ fits d c∧ fits d e:=by
  simp only [fits,List.mem_append]; grind
lemma fits.bound (h:fits d c):c.sum≤ width d c:=by
  induction c with
  | nil => simp
  | cons j c ih =>
    obtain ⟨ha,hb⟩:=zat.mp h
    rw [List.sum_cons,zbr]
    exact Nat.add_le_add ha (ih hb)
lemma zB:c∈ book d n↔ c.length= n∧ fits d c:=by
  induction n generalizing c with
  | zero => cases c <;> simp [book]
  | succ n ih =>
    cases c with
    | nil => simp [book]
    | cons j c => simp [book,ih,and_comm,and_left_comm]
lemma zX (h:c∈ book d n):width d c= n*d:=by rw [width,(zB.mp h).1]
lemma zay (h:c∈ book d n):fits d c:=(zB.mp h).2
lemma zgz (h:fits d c):c∈ book d c.length:=zB.mpr ⟨rfl,h⟩
lemma zfb (d n:ℕ) :
    Set.InjOn (fun p:ℕ × zb => p.1::p.2) ↑(range (d+1) ×ˢ book d n):=by
  intro p _ q _ he
  exact Prod.ext (List.cons.inj he).1 (List.cons.inj he).2
lemma zbV {α:Type*} [AddCommMonoid α] (f:zb→α) (d n:ℕ) :
    (∑ c∈ book d (n+1),f c) = ∑ j∈ range (d+1),∑ c∈ book d n,f (j::c):=by
  rw [book,sum_image (zfb d n),sum_product]
lemma zjn (d n:ℕ): (book d n).card=(d+1)^n:=by
  induction n with
  | zero => simp [book]
  | succ n ih =>
    rw [book,card_image_of_injOn (zfb ..),card_product,card_range,ih,pow_succ']
lemma zjp {α:Type*} [AddCommMonoid α] (f:zb→α) (d n m:ℕ) :
    ∑ c∈ book d (n+m),f c =
      ∑ a∈ book d n,∑ b∈ book d m,f (a++b):=by
  induction n generalizing f with
  | zero => simp [book]
  | succ n ih =>
    rw [Nat.succ_add,zbV,zbV (fun c => ∑ b∈ book d m,f (c++b))]
    exact sum_congr rfl (fun i _ => ih (fun a => f (i::a)))
lemma zcK (d j:ℕ):0≤ rowMass d j:=by unfold rowMass; have:=zy; positivity
lemma zpP (h:j≤ d):0< rowMass d j:=by
  have:=Nat.choose_pos h
  unfold rowMass
  have:=zy
  positivity
lemma zp (d:ℕ) (c:zb):0≤ pay d c:=by
  induction c with
  | nil => exact zero_le_one
  | cons _ _ ih => exact mul_nonneg (zcK ..) ih
lemma zdX (h:fits d c):0< pay d c:=by
  induction c with
  | nil => exact one_pos
  | cons _ _ ih =>
    obtain ⟨hj,hc⟩:=zat.mp h
    exact mul_pos (zpP hj) (ih hc)
lemma zpQ (d:ℕ): (∑ j∈ range (d+1),rowMass d j)=1:=by
  simp_rw [← zcJ]
  rw [← zrx d (range (d+1)) (fun j w => mark (ones w= j))]
  refine (zrw d (g:=fun _ => 1) ?_).trans (zeK d 1)
  intro w hw
  have hh:ones w∈ range (d+1):=mem_range.mpr
      (Nat.lt_succ_of_le ((zdR _).trans_eq hw))
  rw [sum_eq_single_of_mem _ hh]
  · simp [mark]
  · intro j _ hj
    simp [mark,Ne.symm hj]
lemma zbh (d n:ℕ): (∑ c∈ book d n,pay d c)=1:=by
  induction n with
  | zero => simp [book]
  | succ n ih =>
    rw [zbV]
    simp only [zdV,← mul_sum,ih,mul_one,zpQ]
lemma zom (h:fits d c):pay d c≤1 :=
  (single_le_sum (f:=pay d) (fun _ _ => zp ..) (zgz h)).trans
    (zbh ..).le
end za.Raw
end
noncomputable section
namespace za.zd
open zc zc.ModBlock Real Finset
abbrev Ring3 (D:ℕ):=ZMod (3^D)
abbrev Coupling (D:ℕ):=Ring3 D × Ring3 D→ℝ
variable {k n m D:ℕ}
lemma zoK {u a:ℕ} (hu : ¬3^k∣ u) (hd:3^(n+k)∣ a*u) :
    3^n∣ a:=by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have ha:3∣ a:=by
      by_contra hg
      have hc:=(Nat.prime_three.coprime_iff_not_dvd.mpr hg).pow_left k
      exact hu (hc.dvd_of_dvd_mul_left
        (dvd_trans (pow_dvd_pow 3 (show k≤ n+1+k by omega)) hd))
    obtain ⟨a,rfl⟩:=ha
    rw [show n+1+k= n+k+1 by omega,pow_succ',mul_assoc] at hd
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left _ (ih (Nat.dvd_of_mul_dvd_mul_left (by decide) hd))
lemma znf {u v:Ring3 D} (hk:k≤ D) (hd:low k u≠low k v) :
    ¬3^k∣(u-v).val:=by
  intro hc
  have he:low k (u-v)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hc
  have hh:=zgR hk (u-v) v
  rw [he,zero_add,sub_add_cancel] at hh
  exact hd hh
lemma zni {u:Ring3 D} (hk:k≤ D) (hd : ¬ 3^k∣ u.val) (x:Ring3 D) :
    Set.InjOn (fun j:ℕ => x+j • u) ↑(range (3^(D-k))):=by
  have hl {i j:ℕ} (hi:i∈ range (3^(D-k))) (he:i • u= j • u):i≤ j:=by
    by_contra! hn
    have h₁: (i-j) • u=0:=by
      apply add_right_cancel (b:=j • u)
      rw [← add_nsmul,Nat.sub_add_cancel hn.le,he,zero_add]
    have h₂:3^(D-k+k)∣(i-j)*u.val:=by
      rw [Nat.sub_add_cancel hk,← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val,
        ← nsmul_eq_mul]
      exact h₁
    have h₃:=Nat.le_of_dvd (Nat.sub_pos_of_lt hn) (zoK hd h₂)
    have:=mem_range.mp hi
    omega
  intro i hi j hj he
  have h:=add_left_cancel he
  exact le_antisymm (hl hi h) (hl hj h.symm)
lemma zor {a:Ring3 D→ℝ} (ha:Law a) {u:Ring3 D}
    (hk:k≤ D) (hd : ¬ 3^k∣ u.val) (hp:∀ x,a (x+u)= a x) (x:Ring3 D) :
    (3:ℝ)^(D-k)*a x≤1:=by
  have hh (j:ℕ):a (x+j • u)= a x:=by
    induction j with
    | zero => simp
    | succ j ih => rw [succ_nsmul,← add_assoc,hp,ih]
  have hs:=sum_le_univ_sum_of_nonneg (s:=(range (3^(D-k))).image
    (fun j:ℕ => x+j • u)) ha.nonneg
  rw [sum_image (zni hk hd x),ha.total] at hs
  simp only [hh] at hs
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using hs
lemma zos {a:Ring3 D→ℝ} (ha:Law a) {u:Ring3 D}
    (hk:k≤ D) (hd : ¬ 3^k∣ u.val) (hp:∀ x,a (x+u)= a x) :
    (D:ℝ)*log 3-k*log 3≤ ent a:=by
  have hc (x:Ring3 D):a x≤ exp (-((D:ℝ)*log 3-k*log 3)):=by
    rw [← sub_mul,← Nat.cast_sub hk,← log_pow,exp_neg,exp_log (by positivity)]
    rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
    exact zor ha hk hd hp x
  have hs:Dominated a a:=fun _ h => h
  have ht:=zfC ha hs hc
  rwa [(zaj ha ha hs).2.mpr rfl,add_zero] at ht
lemma zpJ {J:Coupling D} (hJ:Law J) (hk:k≤ D)
    (he:0< ent (push (low k) (right J))) (hz:mi J+mi (shear J)=0) :
    (D:ℝ)*log 3-k*log 3≤ ent (left J):=by
  obtain ⟨u,v,hu,hv,he'⟩:=zkV hJ.right he
  exact zos hJ.left hk (znf hk he') (znu hJ hz hu hv)
lemma zjV (hk:k≤ D) {α:ℝ} (hα:0<α) :
    ∃ T:ℝ,0< T∧∀ J:Coupling D,Law J →
      α≤ ent (push (low k) (right J)) →
      T*(mi J+mi (shear J))≤1 →
      (D:ℝ)*log 3-k*log 3-1≤ ent (left J):=by
  let bad:Set (Coupling D) :=
    ({J | Law J} ∩ {J | α≤ ent (push (low k) (right J))}) ∩
      {J | ent (left J)≤(D:ℝ)*log 3-k*log 3-1}
  have hc:IsCompact bad:=by
    refine ((zmG _).inter_right ?_).inter_right ?_
    · exact isClosed_le continuous_const
        (zbx.comp ((zkd _).comp zfv))
    · exact isClosed_le (zbx.comp zft) continuous_const
  by_cases hb:bad.Nonempty
  · let F:=fun J:Coupling D => miExt J+miExt (shear J)
    have hf:Continuous F:=zfu.add (zfu.comp zke)
    have he (J:Coupling D) (hj:Law J):F J= mi J+mi (shear J):=by
      rw [zbE hj,zbE hj.shear]; rfl
    obtain ⟨J,hJ,hmin⟩:=hc.exists_isMinOn hb hf.continuousOn
    have hj:Law J:=hJ.1.1
    have hpos:0< F J:=by
      rw [he J hj]
      refine lt_of_le_of_ne (add_nonneg (zL hj) (zL hj.shear)) ?_
      intro hn
      have hh:=zpJ hj hk (hα.trans_le hJ.1.2) hn.symm
      linarith only [hh,show ent (left J)≤(D:ℝ)*log 3-k*log 3-1 from hJ.2]
    refine ⟨2/F J,by positivity,?_⟩
    intro P hP heP hs
    by_contra! hlt
    have hv:=isMinOn_iff.mp hmin P ⟨⟨hP,heP⟩,hlt.le⟩
    rw [he P hP] at hv
    have ht:=mul_le_mul_of_nonneg_left hv (by positivity: (0:ℝ)≤2/F J)
    rw [div_mul_cancel₀ _ hpos.ne'] at ht
    linarith only [ht,hs]
  · exact ⟨1,one_pos,fun P hP heP _ =>
      le_of_not_gt (fun hlt => hb ⟨P,⟨hP,heP⟩,hlt.le⟩)⟩
end za.zd
end
noncomputable section
namespace za.zd
open zc zc.ModBlock Real Finset
def Rigid (K:ℕ) (α T:ℝ):Prop :=
  ∀ D≤ K,∀ k≤ D,∀ J:Coupling D,Law J →
    α≤ ent (push (low k) (right J)) →
    T*(mi J+mi (shear J))≤1 →
    (D:ℝ)*log 3-k*log 3-1≤ ent (left J)
lemma zrB (K:ℕ) {α:ℝ} (hα:0<α) :
    ∃ T,0< T∧ Rigid K α T:=by
  have hp (D k:ℕ):∃ T:ℝ,0< T∧(k≤ D →
      ∀ J:Coupling D,Law J→α≤ ent (push (low k) (right J)) →
      T*(mi J+mi (shear J))≤1 →
      (D:ℝ)*log 3-k*log 3-1≤ ent (left J)):=by
    by_cases h:k≤ D
    · obtain ⟨T,hT,ht⟩:=zjV h hα
      exact ⟨T,hT,fun _ => ht⟩
    exact ⟨1,one_pos,fun he => (h he).elim⟩
  choose t ht hr using fun D k => hp D k
  let S :=∑ D∈ range (K+1),∑ k∈ range (K+1),t D k
  have hs (D:ℕ):0 ≤ ∑ k∈ range (K+1),t D k :=
    sum_nonneg (fun _ _ => (ht _ _).le)
  have hn:0≤ S:=sum_nonneg (fun D _ => hs D)
  refine ⟨1+S,by positivity,?_⟩
  intro D hD k hk J hJ he hmi
  refine hr D k hk J hJ he (le_trans ?_ hmi)
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (zL hJ) (zL hJ.shear))
  have ht₀:t D k ≤ ∑ j∈ range (K+1),t D j :=
    single_le_sum (f:=t D) (fun _ _ => (ht _ _).le) (show k∈ range (K+1) from mem_range.mpr (by omega))
  have ht₁: (∑ j∈ range (K+1),t D j)≤ S :=
    single_le_sum (fun i _ => hs i) (show D∈ range (K+1) from mem_range.mpr (by omega))
  linarith only [ht₀,ht₁]
variable {D k K:ℕ} {α T M γ P:ℝ}
lemma zqe (hα:0<α) (hT:0< T) (hM:0< M) (hγ:0≤γ)
    (hr:Rigid K α T) (hD:D≤ K) (hk:k≤ D) (hm: (k:ℝ)*log 3+1≤ M)
    (hP:M+γ*M≤ P) {J:Coupling D} (hJ:Law J) {a:Ring3 D→ℝ}
    (ha:Law a) (hs:Dominated (left J) a)
    (hc: (D:ℝ)*log 3+log (zh 2 a)≤ P) :
    (D:ℝ)*log 3+(ent (left J)+2*(∑ x,left J x*log (a x))) ≤
      P+γ*α-γ*ent (push (low k) (right J))+γ*M*T*(mi J+mi (shear J)):=by
  let H:=ent (push (low k) (right J))
  let I:=mi J+mi (shear J)
  have h₁:=zhH ha hJ.left hs 2
  have h₂:=zqd ha hJ.left hs (by norm_num: (0:ℝ)≤2)
  have hh:H≤ M:=by
    have hv:=zfT (hJ.right.push (low k))
    rw [ZMod.card,Nat.cast_pow,Nat.cast_ofNat,log_pow] at hv
    exact hv.trans (by linarith only [hm])
  have hi:0≤ I:=add_nonneg (zL hJ) (zL hJ.shear)
  have ht:=mul_nonneg hT.le hi
  have hpen:=mul_nonneg (mul_nonneg hγ hM.le) ht
  by_cases he:H≤α
  · linarith only [h₁,hc,hpen,mul_le_mul_of_nonneg_left he hγ]
  have hu:=mul_le_mul_of_nonneg_left hh hγ
  by_cases hf:T*I≤1
  · have h₃:=hr D hD k hk J hJ (le_of_not_ge he) hf
    linarith only [h₂,h₃,hpen,hu,hP,hm,mul_nonneg hγ hα.le]
  · have h₃:=mul_le_mul_of_nonneg_left (le_of_not_ge hf) (mul_nonneg hγ hM.le)
    linarith only [h₁,hc,h₃,hu,mul_nonneg hγ hα.le]
variable {Ω:Type*} [Fintype Ω] {m:ℕ} {Q:Ω→ℝ} {a:Ring3 m→ℝ}
    (X Y:Ω→ Ring3 m)
def headH (Q:Ω→ℝ) (j D k:ℕ) (s:Ring3 j × Ring3 j):ℝ :=
  ent (push (low k) (cond Q (past j X Y) (block j D ∘ Y) s))
lemma zmg (hQ:Law Q) (j:ℕ) (hk:k≤ D) :
    zS Y X Q (j+k)-zS Y X Q j ≤
      ∑ s,push (past j X Y) Q s*headH X Y Q j D k s:=by
  refine (zhj X Y hQ j k).trans_eq ?_
  have he:low k ∘ block j D ∘ Y= block j k ∘ Y:=by
    funext v
    simp only [Function.comp_apply,low,block,ZMod.val_natCast,ZMod.natCast_eq_natCast_iff]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 hk)
  simp only [headH,zoY,he]
  rfl
end za.zd
end
noncomputable section
namespace za.zd
open zc zc.ModBlock Real Finset
def AtCost {m:ℕ} (a:Ring3 m→ℝ) (j D:ℕ) (P:ℝ):Prop :=
  ∀ s:Ring3 j,0< push (low j) a s →
    (D:ℝ)*log 3+log (zh 2 (cond a (low j) (block j D) s))≤ P
def diff (f:ℕ→ℝ) (j t:ℕ):=f (j+t)-f j
def full (k:ℕ):=(k:ℝ)*log 3
lemma zaE (k:ℕ):0≤ full k:=mul_nonneg (Nat.cast_nonneg k) (zaU 3).le
lemma zaD:Monotone full :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (zaU 3).le
@[simp] lemma zck:full 0=0:=by simp [full]
@[simp] lemma zaQ (n m:ℕ):full (n+m)= full n+full m:=by simp [full,add_mul]
lemma zkt (f:ℕ→ℝ) (j t u:ℕ) :
    diff f j (t+u)= diff f j t+diff f (j+t) u:=by
  simp only [diff,add_assoc]
  ring
variable {Ω:Type*} [Fintype Ω] {m j D k K:ℕ} {Q:Ω→ℝ}
    {a:Ring3 m→ℝ} (X Y:Ω→ Ring3 m) {P α T M γ:ℝ}
def profit (Q:Ω→ℝ) (a:Ring3 m→ℝ) (k:ℕ) :=
  full k+potential X Y Q a 2 k
def deficit (Q:Ω→ℝ) (k:ℕ):=full k-zS Y X Q k
lemma zhl (j D:ℕ) :
    diff (profit X Y Q a) j D =
    full D+diff (potential X Y Q a 2) j D:=by
  simp only [diff,profit,zaQ]
  ring
lemma zfF (j D:ℕ) :
    diff (deficit X Y Q) j D= full D-diff (zS Y X Q) j D:=by
  simp only [diff,deficit,zaQ]
  ring
lemma zdl (hQ:Law Q):Monotone (deficit X Y Q):=by
  intro j l hj
  obtain ⟨D,rfl⟩:=Nat.exists_eq_add_of_le hj
  have he:=(zhj X Y hQ j D).trans
    (zjW hQ (past j X Y) (block j D ∘ Y))
  rw [ZMod.card,Nat.cast_pow,Nat.cast_ofNat,log_pow] at he
  apply sub_nonneg.mp
  change 0≤ diff (deficit X Y Q) j D
  rw [zfF]
  exact sub_nonneg.mpr he
lemma zeZ (hQ:Law Q) (ha:Law a) (hs:Dominated (push X Q) a)
    (hc:AtCost a j D P):diff (profit X Y Q a) j D≤ P:=by
  rw [zhl,add_comm,← le_sub_iff_add_le]
  apply (zcD X Y hQ ha hs 2 j D).trans
  let w:=push (past j X Y) Q
  have hw:=hQ.push (past j X Y)
  refine le_trans (sum_le_sum (g:=fun s => w s*(P-full D)) ?_) ?_
  · intro s _
    rcases (hw.nonneg s).eq_or_lt with h | h
    · simp [w,← h]
    obtain ⟨hp,hb⟩:=zhv X Y hQ ha hs j D h
    apply mul_le_mul_of_nonneg_left _ h.le
    have he:=zhH (ha.cond _ _ hp)
      (hQ.cond (past j X Y) (block j D ∘ X) h) hb 2
    exact he.trans (le_sub_iff_add_le.mpr (by rw [add_comm]; exact hc _ hp))
  · rw [← sum_mul]
    exact le_of_eq (by unfold w; rw [hw.total,one_mul])
lemma zoJ (hQ:Law Q) (ha:Law a) (hs:Dominated (push X Q) a)
    (hc:AtCost a j D P) (hj:j+D≤ m)
    (hα:0<α) (hT:0< T) (hM:0< M) (hγ:0≤γ) (hr:Rigid K α T)
    (hD:D≤ K) (hk:k≤ D) (hm:full k+1≤ M)
    (hP:M+γ*M≤ P) :
    diff (profit X Y Q a) j D+γ*(full k-diff (deficit X Y Q) j k) ≤
      P+γ*α+γ*M*T*diff (info X Y Q) j D:=by
  let w:=push (past j X Y) Q
  let S:=score X Y Q a 2 j D
  let U:=blockInfo X Y Q j D
  let H:=headH X Y Q j D k
  have hw:Law w:=hQ.push _
  have hpt (s:Ring3 j × Ring3 j) (hp:0< w s) :
      S s+γ*H s≤ P+γ*α-full D+γ*M*T*U s:=by
    obtain ⟨hz,hb⟩:=zhv X Y hQ ha hs j D hp
    have hJ:=hQ.cond (past j X Y) (current j D X Y) hp
    have hA:=ha.cond (low j) (block j D) hz
    have hdom:Dominated (left (cond Q (past j X Y) (current j D X Y) s))
        (cond a (low j) (block j D) s.1):=by rw [current,zdE]; exact hb
    have he:=zqe hα hT hM hγ hr hD hk hm hP hJ hA hdom (hc _ hz)
    simp only [current,zdE,zhw] at he
    unfold S H U score headH blockInfo full current
    linarith only [he]
  have hsum: (∑ s,w s*S s)+γ * ∑ s,w s*H s ≤
      (∑ s,w s)*(P+γ*α-full D)+γ*M*T * ∑ s,w s*U s:=by
    rw [sum_mul,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum ?_
    intro s _
    rcases (hw.nonneg s).eq_or_lt with hp | hp
    · simp [← hp]
    linarith only [mul_le_mul_of_nonneg_left (hpt s hp) hp.le]
  rw [hw.total,one_mul] at hsum
  rw [zhl,zfF,sub_sub_cancel]
  have hs₀:diff (potential X Y Q a 2) j D ≤ ∑ s,w s*S s :=
    zcD X Y hQ ha hs 2 j D
  have hh:diff (zS Y X Q) j k ≤ ∑ s,w s*H s:=zmg X Y hQ j hk
  have hu: (∑ s,w s*U s)≤ diff (info X Y Q) j D:=zgB X Y hQ hj
  linarith only [hs₀,hsum,mul_le_mul_of_nonneg_left hh hγ,
    mul_le_mul_of_nonneg_left hu (mul_nonneg (mul_nonneg hγ hM.le) hT.le)]
end za.zd
end
noncomputable section
namespace za.zd
open zc.ModBlock Real Finset
variable {n l:ℕ} {M B γ α T:ℝ} {f g a w u e:ℕ→ℝ}
lemma zeA (f:ℕ→ℝ) (n l:ℕ)
    (h:∀ j≤ n+l,0≤ f j∧ f j≤ f (n+l)) :
    ∑ i∈ range n,diff f i l≤ l*f (n+l):=zqG f n l h
lemma zqE (f:ℕ→ℝ) (hf:f 0=0)
    (hb:∀ j t,j+t≤ n+l→ diff f j t≤ B*t) :
    l*(f (n+l)-B*l) ≤ ∑ i∈ range n,diff f i l:=by
  simp only [diff]
  rw [zhR]
  have he : ∑ _i∈ range l,(f (n+l)-B*l)= l*(f (n+l)-B*l):=by
    simp only [sum_const,card_range,nsmul_eq_mul]
  rw [← he]
  apply sum_le_sum
  intro i hi
  have hi':=mem_range.mp hi
  have h₁:=hb 0 i (by omega)
  have h₂:=hb (n+i) (l-i) (by omega)
  rw [diff,zero_add,hf] at h₁
  rw [diff,show n+i+(l-i)= n+l by omega,Nat.cast_sub hi'.le] at h₂
  linarith only [h₁,h₂]
structure Scores (n:ℕ) (f g a w u e:ℕ→ℝ) (B M:ℝ):Prop where
  fzero:f 0=0
  gzero:g 0=0
  ezero:e 0=0
  gmono:∀ j≤ n,0≤ g j∧ g j≤ g n
  amono:∀ j≤ n,0≤ a j∧ a j≤ a n
  wmono:∀ j≤ n,0≤ w j∧ w j≤ w n
  umono:∀ j≤ n,0≤ u j∧ u j≤ u n
  fcap:∀ j t,j+t≤ n→ diff f j t≤ B*t
  ecap:∀ j t,j+t≤ n→ diff e j t≤ M*t
def Bills (n l:ℕ) (f g a w u e:ℕ→ℝ) (α γ T:ℝ):Prop :=
  ∀ i,i+l≤ n →
    diff f i l+γ*l*(diff e i 1-diff g i 1) ≤
      diff a i l+γ*l*α+γ*α*diff w i l+γ*l*T*diff u i l
def fee (B M γ:ℝ) (l:ℕ):=(M+B/γ)*l
lemma zqF (hs:Scores (n+l) f g a w u e B M)
    (h:Bills (n+l) l f g a w u e α γ T)
    (hg:0<γ) (ha:0<α) (ht:0< T) :
    l*(f (n+l)-B*l)+γ*l*(e (n+l)-M*l-g (n+l)) ≤
      l*a (n+l)+n*(γ*l*α)+γ*α*(l*w (n+l))+γ*l*T*(l*u (n+l)):=by
  have hb:=sum_le_sum (s:=range n) (fun i hi => h i
    (Nat.add_le_add_right (mem_range.mp hi).le l))
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_add_distrib,sum_add_distrib,
    sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,← mul_sum] at hb
  have he (F:ℕ→ℝ) : ∑ i∈ range n,diff F i 1= F n-F 0:=sum_range_sub F n
  rw [he,he,hs.ezero,hs.gzero,sub_zero,sub_zero] at hb
  refine le_trans ?_ (hb.trans ?_)
  · have h₁:=hs.ecap n l le_rfl
    have h₂:=(hs.gmono n (by omega)).2
    rw [diff] at h₁
    exact add_le_add (zqE f hs.fzero hs.fcap)
      (mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) (by positivity))
  · exact add_le_add
      (add_le_add (add_le_add (zeA a n l hs.amono) le_rfl)
        (mul_le_mul_of_nonneg_left (zeA w n l hs.wmono) (by positivity)))
      (mul_le_mul_of_nonneg_left (zeA u n l hs.umono) (by positivity))
lemma zqD (hs:Scores n f g a w u e B M)
    (h:Bills n l f g a w u e α γ T)
    (hl:0< l) (hg:0<γ) (ha:0<α) (ht:0< T)
    (hm:0≤ M) (hb:0≤ B) :
    e n≤ g n+α*(n+w n)+fee B M γ l+max (a n-f n) 0/γ+T*l*u n:=by
  have hu:=(hs.umono n le_rfl).1
  have hw:=(hs.wmono n le_rfl).1
  have hd:=(hs.gmono n le_rfl).1
  have hx:=le_max_right (a n-f n) 0
  by_cases hn:l≤ n
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le' hn
    have hh:=zqF hs h hg ha ht
    have hy:=le_max_left (a (j+l)-f (j+l)) 0
    have hz: (0:ℝ)≤ l*(γ*l*α):=by positivity
    apply le_of_mul_le_mul_left _ (by positivity: (0:ℝ)< l*γ)
    rw [fee,Nat.cast_add]
    have h₁:=mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg l)
    have h₂:=congrArg (fun x:ℝ => l*x) (mul_div_cancel₀
      (max (a (j+l)-f (j+l)) 0) hg.ne')
    have h₃:=congrArg (fun x:ℝ => (l:ℝ)*l*x) (mul_div_cancel₀ B hg.ne')
    linarith only [hh,h₁,h₂,h₃,hz]
  · have he:=hs.ecap 0 n (by omega)
    rw [diff,zero_add,hs.ezero,sub_zero] at he
    have hh:=mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge hn)) hm
    unfold fee
    linarith only [he,hh,hd,show 0≤α*(n+w n) by positivity,
      show 0≤ B/γ*l by positivity,div_nonneg hx hg.le,
      show 0≤ T*l*u n by positivity]
end za.zd
end
noncomputable section
namespace za.zd
open zc zc.ModBlock Real Finset
def span (r:ℕ→ℕ) (i j:ℕ):=r (i+j)-r i
structure zag {m:ℕ} (a:Ring3 m→ℝ) (n:ℕ) (r k:ℕ→ℕ)
    (A w e:ℕ→ℝ) (B M:ℝ):Prop where
  law:Law a
  mono:Monotone r
  start:r 0=0
  finish:r n= m
  azero:A 0=0
  amono:Monotone A
  wzero:w 0=0
  wmono:Monotone w
  ezero:e 0=0
  head:∀ i< n,k i≤ span r i 1∧ diff e i 1= full (k i)∧ full (k i)+1≤ M
  cap:∀ i t,i+t≤ n→ AtCost a (r i) (span r i t) (B*t)
structure Pricing {m:ℕ} (a:Ring3 m→ℝ) (n l K:ℕ) (r:ℕ→ℕ)
    (A w:ℕ→ℝ) (M α γ:ℝ):Prop where
  pos:0< l
  margin:∀ i,i+l≤ n→ M+γ*l*M≤ diff A i l
  cost:∀ i,i+l≤ n→ AtCost a (r i) (span r i l) (diff A i l+γ*l*(α/2))
  wide:∀ i,i+l≤ n→ K< span r i l→ l*M≤α*diff w i l
variable {m n l K:ℕ} {r k:ℕ→ℕ} {A w e:ℕ→ℝ} {B M α γ T:ℝ}
    {a:Ring3 m→ℝ} {Ω:Type*} [Fintype Ω] {Q:Ω→ℝ}
    (X Y:Ω→ Ring3 m)
lemma zce (hr:Monotone r) (f:ℕ→ℝ) (i t:ℕ) :
    diff (f ∘ r) i t= diff f (r i) (span r i t):=by
  simp only [diff,span,Function.comp_apply,Nat.add_sub_of_le (hr (Nat.le_add_right i t))]
lemma zag.zam (h:zag a n r k A w e B M) {i t:ℕ} (hi:i+t≤ n) :
    r i+span r i t≤ m:=by
  rw [span,Nat.add_sub_of_le (h.mono (Nat.le_add_right ..))]
  exact (h.mono hi).trans_eq h.finish
lemma zag.zmf (h:zag a n r k A w e B M) {i t:ℕ} (hi:i+t≤ n) :
    diff e i t≤ M*t:=by
  induction t with
  | zero => simp [diff]
  | succ t ih =>
    rw [zkt,Nat.cast_succ]
    obtain ⟨_,hh,hm⟩:=h.head (i+t) (by omega)
    rw [hh]
    linarith only [hm,ih (by omega)]
lemma zag.scores (h:zag a n r k A w e B M) (hQ:Law Q)
    (hs:Dominated (push X Q) a) :
    Scores n (profit X Y Q a ∘ r) (deficit X Y Q ∘ r) A w (info X Y Q ∘ r) e B M:=by
  refine ⟨?_,?_,h.ezero,?_,?_,?_,?_,?_,fun _ _ hi => h.zmf hi⟩
  · simp only [Function.comp_apply,h.start,profit,zck,zoE X Y hQ h.law,add_zero]
  · simp only [Function.comp_apply,h.start,deficit,zck,zec Y X hQ,sub_zero]
  · intro j hj
    have hg:=(zdl X Y hQ).comp h.mono
    have h₀: (deficit X Y Q ∘ r) 0=0:=by
      simp only [Function.comp_apply,h.start,deficit,zck,zec Y X hQ,sub_zero]
    exact ⟨h₀.symm.le.trans (hg (Nat.zero_le _)),hg hj⟩
  · exact fun _ hj => ⟨h.azero.symm.le.trans (h.amono (Nat.zero_le _)),h.amono hj⟩
  · exact fun _ hj => ⟨h.wzero.symm.le.trans (h.wmono (Nat.zero_le _)),h.wmono hj⟩
  · exact fun _ hj => ⟨zmj X Y hQ _,zgA X Y hQ (h.mono hj) h.finish.le⟩
  · intro i t hi
    rw [zce h.mono]
    exact zeZ X Y hQ h.law hs (h.cap i t hi)
lemma zag.bills (h:zag a n r k A w e B M) (hQ:Law Q)
    (hs:Dominated (push X Q) a)
    (hp:Pricing a n l K r A w M α γ)
    (hα:0<α) (hγ:0<γ) (hT:0< T) (hm:0< M) (hr:Rigid K (α/2) T) :
    Bills n l (profit X Y Q a ∘ r) (deficit X Y Q ∘ r) A w (info X Y Q ∘ r) e α γ (M*T):=by
  intro i hi
  have hl:=hp.pos
  obtain ⟨hk,he,hk'⟩:=h.head i (by omega)
  have hk₁:k i≤ span r i l :=
    hk.trans (Nat.sub_le_sub_right (h.mono (by omega)) _)
  have hh:0≤ diff w i l:=sub_nonneg.mpr (h.wmono (Nat.le_add_right ..))
  have hg:0≤ diff (deficit X Y Q ∘ r) i 1 :=
    sub_nonneg.mpr (((zdl X Y hQ).comp h.mono) (Nat.le_add_right ..))
  have hu:0≤ diff (info X Y Q ∘ r) i l :=
    sub_nonneg.mpr (zgA X Y hQ (h.mono (Nat.le_add_right ..)) ((h.mono hi).trans h.finish.le))
  rw [zce h.mono,he]
  by_cases hD:span r i l≤ K
  · have ht:diff (deficit X Y Q) (r i) (k i)≤ diff (deficit X Y Q ∘ r) i 1:=by
      rw [zce h.mono]
      exact sub_le_sub ((zdl X Y hQ) (Nat.add_le_add_left hk _)) le_rfl
    have h₀:0≤γ*l*(α/2):=by positivity
    have h₁:=zoJ X Y hQ h.law hs (hp.cost i hi) (h.zam hi)
      (half_pos hα) hT hm (by positivity:0≤γ*l) hr hD hk₁ hk'
      ((hp.margin i hi).trans (le_add_of_nonneg_right h₀))
    rw [zce h.mono (info X Y Q)]
    linarith only [h₁,mul_le_mul_of_nonneg_left ht (by positivity:0≤γ*l),
      mul_nonneg (mul_pos hγ hα).le hh]
  · have h₁:=zeZ X Y hQ h.law hs (hp.cost i hi)
    have h₂:=hp.wide i hi (lt_of_not_ge hD)
    have h₃:full (k i)-diff (deficit X Y Q ∘ r) i 1≤ M:=by linarith only [hg,hk']
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hγ.le,
      mul_le_mul_of_nonneg_left h₃ (by positivity:0≤γ*l),
      mul_nonneg (by positivity:0≤γ*l*(M*T)) hu,
      show 0≤γ*l*α by positivity]
end za.zd
end
noncomputable section
namespace za.zd
open zc zc.ModBlock Real Finset
def logPair {m:ℕ} (a:Ring3 m→ℝ):=full m+log (zh 2 a)
def drop2 {m:ℕ} (a b:Ring3 m→ℝ) :=
  log (zh 2 a/zh 2 (convolve a b))
def excessRate (B M γ T:ℝ) (l:ℕ) :=
  fee B M γ l+γ⁻¹+2*M*T*l+1
variable {m n l K:ℕ} {r k:ℕ→ℕ} {A w e:ℕ→ℝ} {B M α γ T q:ℝ}
    {a b:Ring3 m→ℝ}
lemma zlM (ha:Law a) (hb:Law b)
    (hq:∀ y,b y≤ exp (-q)) :
    let Q:=gibbs 2 a b
    let X:Ring3 m × Ring3 m→ Ring3 m:=Prod.fst
    let Y:Ring3 m × Ring3 m→ Ring3 m:=Prod.snd
    let L:=drop2 a b
    Law Q∧ Dominated (push X Q) a ∧
      info X Y Q m≤2*L∧ deficit X Y Q m≤ full m-q+L ∧
      logPair a-L≤ profit X Y Q a m:=by
  let Q:=gibbs 2 a b
  let X:Ring3 m × Ring3 m→ Ring3 m:=Prod.fst
  let Y:Ring3 m × Ring3 m→ Ring3 m:=Prod.snd
  have hl:=zbc ha hb (by norm_num: (1:ℝ)<2)
  obtain ⟨hs,he⟩:=zlQ ha hb (by norm_num: (1:ℝ)<2)
  obtain ⟨hi,_,hh⟩:=zlN ha hb (by norm_num: (1:ℝ)<2) hq
  have hs':Dominated (push X Q) a:=by rw [show X= Prod.fst by rfl,zef]; exact hs
  refine ⟨hl,hs',?_,?_,?_⟩
  · rw [zmi,zeh,zoZ]
    unfold drop2
    linarith only [hi]
  · have hpair:SameInfo (pair Y X) (pair X Y):=by
      intro u v
      simp only [pair,Prod.mk.injEq,and_comm]
    change full m-zS Y X Q m≤_
    rw [zhh,hpair.H_eq]
    unfold H X Y
    rw [zeh,zef]
    unfold Q drop2
    linarith only [hh]
  · rw [profit,zoD Prod.fst Prod.snd hl ha hs' 2,zeh,zef]
    unfold logPair drop2
    rw [log_div (zG ha 2).ne' (zG (ha.convolve hb) 2).ne']
    linarith only [he]
lemma zkU (hB:0≤ B) (hM:0< M) (hγ:0<γ) (hT:0< T)
    (l:ℕ):0< excessRate B M γ T l:=by
  unfold excessRate fee
  positivity
lemma zag.noise (h:zag a n r k A w e B M)
    (hp:Pricing a n l K r A w M α γ)
    (hα:0<α) (hγ:0<γ) (hT:0< T) (hM:0< M) (hB:0≤ B)
    (hr:Rigid K (α/2) T) (hb:Law b) (hq:∀ y,b y≤ exp (-q)) :
    e n≤ full m-q+α*(n+w n) +
      excessRate B M γ T l*(1+drop2 a b+max (A n-logPair a) 0):=by
  let Q:=gibbs 2 a b
  let X:Ring3 m × Ring3 m→ Ring3 m:=Prod.fst
  let Y:Ring3 m × Ring3 m→ Ring3 m:=Prod.snd
  obtain ⟨hl,hs,hi,hd,hf⟩:=zlM h.law hb hq
  have hw:=zqD (h.scores X Y hl hs)
    (h.bills X Y hl hs hp hα hγ hT hM hr) hp.pos hγ hα (by positivity) hM.le hB
  simp only [Function.comp_apply,h.finish] at hw
  let D:=max (A n-logPair a) 0
  have hD:0≤ D:=le_max_right _ _
  have hL:0≤ drop2 a b:=zgn h.law hb (by norm_num: (1:ℝ)<2)
  have hmax:max (A n-profit X Y Q a m) 0≤ D+drop2 a b:=by
    refine max_le ?_ (add_nonneg hD hL)
    unfold X Y Q
    linarith only [hf,show A n-logPair a≤ D from le_max_left _ _]
  have hfee:0≤ fee B M γ l:=by unfold fee; positivity
  have h₁:=mul_le_mul_of_nonneg_left hi (by positivity:0≤ M*T*l)
  have h₂:=mul_le_mul_of_nonneg_right hmax (by positivity: (0:ℝ)≤γ⁻¹)
  change e n≤_+excessRate B M γ T l*(1+drop2 a b+D)
  unfold excessRate
  rw [div_eq_mul_inv] at hw
  unfold X Y Q at h₂
  linarith only [hw,hd,h₁,h₂,hD,hfee,inv_pos.mpr hγ,
    mul_nonneg hfee hL,mul_nonneg hfee hD,show 0≤ M*T*l by positivity,
    show 0≤ M*T*l*D by positivity]
end za.zd
end
noncomputable section
namespace za.zd
open Finset Real
structure Block where
  t:ℕ
  r:ℕ
  alphabet:Finset ℕ
  inhabited:alphabet.Nonempty
  distinguish:∀ a∈ alphabet,∀ b∈ alphabet,a ≡ b [MOD 2^t]→ a= b
lemma Block.eq {p q:Block} (ht:p.t= q.t) (hr:p.r= q.r)
    (ha:p.alphabet= q.alphabet):p= q:=by
  cases p
  cases q
  congr
def zx (p q:Block) (z:ℕ × ℕ):ℕ:=2^q.t*z.1+3^p.r*z.2
lemma zfM (p q:Block) {a b c d:ℕ}
    (hb:b∈ q.alphabet) (hd:d∈ q.alphabet)
    (he:zx p q (a,b) ≡ zx p q (c,d) [MOD 2^(p.t+q.t)]) :
    a ≡ c [MOD 2^p.t]∧ b= d:=by
  change 2^q.t*a+3^p.r*b ≡ 2^q.t*c+3^p.r*d [MOD 2^(p.t+q.t)] at he
  rw [add_comm p.t,pow_add] at he
  have hc:=he.of_dvd (dvd_mul_right (2^q.t) (2^p.t))
  have hz (n:ℕ):2^q.t*n ≡ 0 [MOD 2^q.t]:=Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)
  have hbd:=((hz a).trans (hz c).symm).add_iff_left.mp hc
  have hcomp:Nat.Coprime (2^q.t) (3^p.r):=Nat.Coprime.pow _ _ (by decide)
  have heq:=q.distinguish b hb d hd (Nat.ModEq.cancel_left_of_coprime hcomp hbd)
  subst d
  exact ⟨Nat.ModEq.mul_left_cancel' (by positivity) (Nat.ModEq.add_right_cancel' _ he),rfl⟩
lemma zfL (p q:Block) :
    Set.InjOn (zx p q) ↑(p.alphabet ×ˢ q.alphabet):=by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  obtain ⟨ha,hb⟩:=mem_product.mp hab
  obtain ⟨hc,hd⟩:=mem_product.mp hcd
  obtain ⟨h₁,h₂⟩:=zfM p q hb hd (by rw [he])
  exact Prod.ext (p.distinguish _ ha _ hc h₁) h₂
def join (p q:Block):Block where
  t:=p.t+q.t
  r:=p.r+q.r
  alphabet:=(p.alphabet ×ˢ q.alphabet).image (zx p q)
  inhabited:=(p.inhabited.product q.inhabited).image _
  distinguish:=by
    intro x hx y hy he
    obtain ⟨⟨a,b⟩,hab,rfl⟩:=mem_image.mp hx
    obtain ⟨⟨c,d⟩,hcd,rfl⟩:=mem_image.mp hy
    obtain ⟨ha,hb⟩:=mem_product.mp hab
    obtain ⟨hc,hd⟩:=mem_product.mp hcd
    obtain ⟨h₁,h₂⟩:=zfM p q hb hd he
    exact congrArg _ (Prod.ext (p.distinguish _ ha _ hc h₁) h₂)
def blank:Block where
  t:=0
  r:=0
  alphabet:={0}
  inhabited:=singleton_nonempty _
  distinguish:=by simp
@[simp] lemma zaS (p q:Block): (join p q).t= p.t+q.t:=rfl
@[simp] lemma zai (p q:Block): (join p q).r= p.r+q.r:=rfl
lemma zbA {p q:Block} {x:ℕ} :
    x∈(join p q).alphabet ↔
      ∃ a∈ p.alphabet,∃ b∈ q.alphabet,2^q.t*a+3^p.r*b= x:=by
  simp only [join,mem_image,Prod.exists,mem_product,zx]
  grind
@[simp] lemma zmr (p q:Block) :
    (join p q).alphabet.card= p.alphabet.card*q.alphabet.card:=by
  rw [join,card_image_of_injOn (zfL p q),card_product]
@[simp] lemma zrS (p:Block):join blank p= p:=by
  apply Block.eq (by simp [blank]) (by simp [blank])
  ext x
  simp [zbA,blank]
@[simp] lemma zrV (p:Block):join p blank= p:=by
  apply Block.eq (by simp [blank]) (by simp [blank])
  ext x
  simp [zbA,blank]
lemma zmq (p q w:Block):join (join p q) w= join p (join q w):=by
  apply Block.eq (by simp [add_assoc]) (by simp [add_assoc])
  ext x
  simp only [zbA,zaS,zai]
  constructor
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,c,hc,rfl⟩
    exact ⟨a,ha,_,⟨b,hb,c,hc,rfl⟩,by rw [pow_add,pow_add]; ring⟩
  · rintro ⟨a,ha,_,⟨b,hb,c,hc,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,b,hb,rfl⟩,c,hc,by rw [pow_add,pow_add]; ring⟩
def pack:List Block→ Block
  | [] => blank
  | p::s => join p (pack s)
@[simp] lemma zau (s u:List Block) :
    pack (s++u)= join (pack s) (pack u):=by
  induction s with
  | nil => simp [pack]
  | cons b s ih => simp [pack,ih,zmq]
@[simp] lemma zbI (p:Block):pack [p]= p:=by simp [pack]
def size (p:Block):=(p.alphabet.card:ℝ)
lemma zv (p:Block):0< size p:=Nat.cast_pos.mpr (card_pos.mpr p.inhabited)
@[simp] lemma zaR (p q:Block):size (join p q)= size p*size q:=by
  simp [size]
lemma zbd {α:Type*} [AddCommMonoid α] (p q:Block) (f:ℕ→α) :
    ∑ x∈(join p q).alphabet,f x =
    ∑ a∈ p.alphabet,∑ b∈ q.alphabet,f (zx p q (a,b)):=by
  rw [join,sum_image (zfL p q),sum_product]
end za.zd
end
noncomputable section
namespace za.zd
open zc zc.ModBlock Real Finset
variable {α β ι:Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {S:Finset ι} {p q:Block}
def freq (S:Finset ι) (f:ι→α) (x:α):ℝ :=
  (∑ i∈ S,if f i= x then 1 else 0)/(S.card:ℝ)
lemma zdr (h:S.Nonempty) (f:ι→α):Law (freq S f) where
  nonneg x:=div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
  total:=by
    simp only [freq,div_eq_mul_inv,← sum_mul]
    rw [sum_comm]
    have hc: (S.card:ℝ)≠0:=(Nat.cast_pos.mpr (card_pos.mpr h)).ne'
    simp [hc]
omit [Fintype α] in
lemma zlB (S:Finset ι) (f:ι→α) (x:α) :
    freq S f x=((S.filter fun i => f i= x).card:ℝ)/S.card:=by
  rw [freq,sum_boole]
lemma zcj (S:Finset ι) (f:ι→α) (g:α→ℝ) :
    (∑ x,freq S f x*g x)=(∑ i∈ S,g (f i))/(S.card:ℝ):=by
  simp only [freq,div_eq_mul_inv,sum_mul]
  rw [sum_comm]
  simp [mul_comm]
omit [Fintype β] in
lemma zgj (S:Finset ι) (f:ι→α) (g:α→β) :
    push g (freq S f)= freq S (g ∘ f):=by
  funext y
  have he:=zcj S f (fun x => if g x= y then 1 else 0)
  simpa only [push,freq,Function.comp_apply,mul_ite,mul_one,mul_zero] using he
def proj (p:Block) (m:ℕ):Ring3 m→ℝ :=
  freq p.alphabet fun x => (x:Ring3 m)
def law (p:Block):=proj p p.r
def diag (p:Block) :=
  (p.alphabet ×ˢ p.alphabet).filter fun u => (u.1:Ring3 p.r)=(u.2:Ring3 p.r)
def pairs (p:Block):=((diag p).card:ℝ)
def energy (p:Block):=logPair (law p)
lemma zoP (p:Block) (m:ℕ):Law (proj p m):=zdr p.inhabited _
lemma valid (p:Block):Law (law p):=zoP p _
lemma zks {z:ℕ × ℕ} :
    z∈ diag p↔ z.1∈ p.alphabet∧ z.2∈ p.alphabet∧(z.1:Ring3 p.r)= z.2:=by
  simp only [diag,mem_filter,mem_product,and_assoc]
lemma zfI (p:Block): (diag p).Nonempty:=by
  obtain ⟨x,hx⟩:=p.inhabited
  exact ⟨(x,x),zks.mpr ⟨hx,hx,rfl⟩⟩
lemma zbJ (p:Block):0< pairs p:=Nat.cast_pos.mpr (card_pos.mpr (zfI p))
lemma zgE (p:Block) (g:Ring3 p.r→ℝ) :
    (∑ x,law p x*g x)=(∑ i∈ p.alphabet,g i)/size p:=zcj _ _ _
lemma zfJ (p:Block) (f:ℕ→ℕ→ℝ) :
    (∑ z∈ diag p,f z.1 z.2) = ∑ i∈ p.alphabet,∑ j∈ p.alphabet,
      if (i:Ring3 p.r)= j then f i j else 0:=by
  rw [diag,sum_filter,sum_product]
lemma zcA (p:Block) :
    pairs p = ∑ i∈ p.alphabet,∑ j∈ p.alphabet,
      if (i:Ring3 p.r)= j then (1:ℝ) else 0:=by
  unfold pairs
  simpa only [sum_const,nsmul_eq_mul,mul_one] using zfJ p (fun _ _ => 1)
lemma zbG {G:Type*} [Fintype G] (a:G→ℝ) :
    zh 2 a = ∑ x,a x*a x:=by simp only [zh,Real.rpow_two,pow_two]
lemma zdP (p:Block):zh 2 (law p)= pairs p/(size p)^2:=by
  rw [zbG,zgE]
  have h (j:ℕ):law p j=(∑ i∈ p.alphabet,
      if (i:Ring3 p.r)= j then (1:ℝ) else 0)/size p:=rfl
  simp_rw [h]
  rw [zcA,sum_comm (s:=p.alphabet)]
  simp only [div_eq_mul_inv,← sum_mul,pow_two,mul_inv,mul_assoc]
lemma zdo (p:Block) :
    energy p= full p.r+log (pairs p)-2*log (size p):=by
  have h:=zv p
  rw [energy,logPair,zdP,log_div (zbJ p).ne' (by positivity),log_pow]
  push_cast
  ring
@[simp] lemma zrU:energy blank=0:=by
  rw [zdo,zcA]
  simp only [size,blank,zck,sum_singleton]
  simp
lemma zfS (p:Block):energy p≤ full p.r:=by
  have hl:zh 2 (law p)≤1:=by
    rw [zbG]
    refine le_trans (sum_le_sum (g:=law p) ?_) (valid p).total.le
    exact fun i _ => mul_le_of_le_one_right ((valid p).nonneg i) ((valid p).zgH i)
  exact add_le_of_nonpos_right (log_nonpos (zG (valid p) 2).le hl)
end za.zd
end
noncomputable section
namespace za.zd
open zc zc.ModBlock Real Finset
def shiftInt (p q:Block) (a b:ℕ):ℤ :=
  2^q.t*(((a:ℤ)-b)/3^p.r)
def shift (p q:Block) (z:ℕ × ℕ):Ring3 q.r:=(shiftInt p q z.1 z.2:ℤ)
def noise (p q:Block):=freq (diag p) (shift p q)
lemma zdQ (p q:Block):Law (noise p q):=zdr (zfI p) _
lemma znQ (p q:Block) (f:Ring3 q.r→ℝ) :
    (∑ x,noise p q x*f x)=(∑ z∈ diag p,f (shift p q z))/pairs p:=zcj _ _ _
lemma natCast3 {m:ℕ} {a b:ℕ} :
    (a:Ring3 m)= b↔(3:ℤ)^m∣(a:ℤ)-b:=by
  rw [eq_comm,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd]
  push_cast
  rfl
variable {p q:Block} {a b c d u v:ℕ}
lemma zlm {m t:ℕ} (he: (2^t*a+3^m*u) ≡ (2^t*b+3^m*v) [MOD 3^m]) :
    a ≡ b [MOD 3^m]:=by
  have hz (w:ℕ):3^m*w ≡ 0 [MOD 3^m]:=Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)
  have hc:Nat.Coprime (3^m) (2^t):=Nat.Coprime.pow _ _ (by decide)
  exact Nat.ModEq.cancel_left_of_coprime hc
    (Nat.ModEq.add_right_cancel ((hz u).trans (hz v).symm) he)
lemma zew (q:Block) (he: (a:Ring3 p.r)= b) :
    (3:ℤ)^p.r*shiftInt p q a b=2^q.t*((a:ℤ)-b):=by
  rw [shiftInt,mul_left_comm,Int.mul_ediv_cancel' (natCast3.mp he)]
lemma zku (p q:Block) (a b u v:ℕ)
    (he: (zx p q (a,u):Ring3 (join p q).r)= zx p q (b,v)) :
    (a:Ring3 p.r)= b:=by
  rw [ZMod.natCast_eq_natCast_iff] at he ⊢
  exact zlm (he.of_dvd (pow_dvd_pow 3 (Nat.le_add_right p.r q.r)))
lemma zfN (q:Block) (he: (a:Ring3 p.r)= b) (u v:ℕ) :
    (zx p q (a,u):Ring3 (join p q).r)= zx p q (b,v) ↔
    (u:Ring3 q.r)+shift p q (a,b)= v:=by
  have hf: (zx p q (a,u):ℤ)-zx p q (b,v) =
      3^p.r*((u:ℤ)+shiftInt p q a b-v):=by
    simp only [zx,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [mul_sub,mul_add (3^p.r:ℤ) (u:ℤ),zew q he]
    ring
  rw [natCast3,hf,zai,pow_add,Int.mul_dvd_mul_iff_left (by positivity)]
  have hh: ((u:ℤ)+shiftInt p q a b-v:Ring3 q.r) =
      (u:Ring3 q.r)+shift p q (a,b)-v:=by simp [shift]
  rw [← sub_eq_zero,← hh]
  simp only [Int.cast_natCast]
  have h₁: (((u:ℤ)+shiftInt p q a b-v:ℤ):Ring3 q.r) =
      (u:Ring3 q.r)+shiftInt p q a b-v:=by push_cast; rfl
  rw [← h₁,ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl
lemma zfK (p q:Block) (a b u v:ℕ) :
    (zx p q (a,u):Ring3 (join p q).r)= zx p q (b,v) ↔
      (a:Ring3 p.r)= b∧(u:Ring3 q.r)+shift p q (a,b)= v:=by
  constructor
  · intro h
    have ha:=zku p q a b u v h
    exact ⟨ha,(zfN q ha u v).mp h⟩
  · rintro ⟨ha,h⟩
    exact (zfN q ha u v).mpr h
lemma zqr (ha: (a:Ring3 p.r)= b) (hc: (c:Ring3 p.r)= b)
    (he:shift p q (a,b)= shift p q (c,b)) :
    a ≡ c [MOD 3^(p.r+q.r)]:=by
  have hf: (3:ℤ)^q.r∣ shiftInt p q a b-shiftInt p q c b:=by
    rw [shift,shift,eq_comm,ZMod.intCast_eq_intCast_iff_dvd_sub] at he
    push_cast at he
    exact he
  have hg:=mul_dvd_mul_left ((3:ℤ)^p.r) hf
  rw [← pow_add,mul_sub,zew q ha,zew q hc,
    ← mul_sub,sub_sub_sub_cancel_right] at hg
  have hh:2^q.t*c ≡ 2^q.t*a [MOD 3^(p.r+q.r)]:=by
    rw [Nat.modEq_iff_dvd]
    push_cast
    rw [← mul_sub]
    exact hg
  exact Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow _ _ (by decide:Nat.Coprime 3 2)) hh.symm
end za.zd
end
noncomputable section
namespace za.zd
open zc zc.ModBlock Real Finset
def translated (q:Block) (y:Ring3 q.r):ℝ :=
  ∑ x,law q x*law q (x+y)
lemma zru (q:Block) (y:Ring3 q.r) :
    translated q y*(size q)^2 =
      ∑ u∈ q.alphabet,∑ v∈ q.alphabet,if (u:Ring3 q.r)+y= v then (1:ℝ) else 0:=by
  have he (u:ℕ):law q ((u:Ring3 q.r)+y) =
      (∑ v∈ q.alphabet,if (u:Ring3 q.r)+y= v then 1 else 0)/size q:=by
    simp only [law,proj,freq,size,eq_comm]
  rw [translated,zgE]
  simp_rw [he]
  simp only [div_eq_mul_inv,← sum_mul]
  have hp:=zv q
  field_simp
lemma zoi (p q:Block) :
    pairs (join p q) = ∑ z∈ diag p,translated q (shift p q z)*(size q)^2:=by
  rw [zcA,zbd]
  have hm (x:ℕ):=zbd p q (fun y => if (x:Ring3 (join p q).r)= y
    then (1:ℝ) else 0)
  simp_rw [hm]
  rw [show (∑ z∈ diag p,translated q (shift p q z)*size q^2) =
    ∑ a∈ p.alphabet,∑ b∈ p.alphabet,
      if (a:Ring3 p.r)= b then translated q (shift p q (a,b))*size q^2 else 0
    from zfJ p (fun a b => translated q (shift p q (a,b))*size q^2)]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  by_cases he: (a:Ring3 p.r)= b
  · simp only [zfK,he,true_and,ite_true,zru]
  · simp only [zfK,he,false_and,ite_false,sum_const_zero]
lemma zkv {m:ℕ} (a b:Ring3 m→ℝ) :
    (∑ x,a x*convolve a b x) =
      ∑ y,b y * ∑ x,a x*a (x+y):=by
  have he:=zev (independent a b) (fun z => a z.1)
  rw [zeH _ a,Fintype.sum_prod_type,sum_comm] at he
  rw [show (∑ x,a x*convolve a b x) =
      ∑ x,left (shear (independent a b)) x*a x
      from sum_congr rfl (fun _ _ => mul_comm _ _),he]
  apply sum_congr rfl
  intro y _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [independent]
  ring
lemma zoh (p q:Block) :
    pairs (join p q)=(∑ x,law q x*convolve (law q) (noise p q) x) *
      pairs p*(size q)^2:=by
  rw [zoi,zkv,← sum_mul]
  change _=(∑ y,noise p q y*translated q y)*_*_
  rw [znQ,div_mul_cancel₀ _ (zbJ p).ne']
lemma zmu (p q:Block) :
    zh 2 (law (join p q))= zh 2 (law p) *
      ∑ x,law q x*convolve (law q) (noise p q) x:=by
  rw [zdP,zdP,zoh,zaR]
  have hp:=zv p
  have hq:=zv q
  field_simp
lemma zfQ (p q:Block) :
    drop2 (law q) (noise p q)≤2*(energy p+energy q-energy (join p q)):=by
  let a:=law q
  let b:=noise p q
  let c:=convolve a b
  let D :=∑ x,a x*c x
  have hd:zh 2 (law (join p q))= zh 2 (law p)*D:=zmu p q
  have hpos:=zG (valid (join p q)) 2
  rw [hd] at hpos
  have hp:=zG (valid p) 2
  have hm:0< D:=pos_of_mul_pos_right hpos hp.le
  have hs:D^2≤ zh 2 a*zh 2 c:=by
    simp only [zbG,← pow_two]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  have ha:=zG (valid q) 2
  have hc:=zG ((valid q).convolve (zdQ p q)) 2
  have hi:=log_le_log (pow_pos hm 2) hs
  rw [log_pow,log_mul ha.ne' hc.ne'] at hi
  unfold energy logPair drop2
  rw [hd,log_div ha.ne' hc.ne',log_mul hp.ne' hm.ne',zai,zaQ]
  push_cast at hi
  linarith only [hi]
lemma zfR (p q:Block):energy (join p q)≤ energy p+energy q:=by
  have hh:=zgn (valid q) (zdQ p q) (by norm_num: (1:ℝ)<2)
  have h:=le_trans hh (zfQ p q)
  linarith only [h]
end za.zd
end
noncomputable section
namespace za.zd
open zc zc.ModBlock Real Finset
def front (p l:Block) (a:ℕ):Ring3 p.r:=↑(2^l.t*a)
def turn (p q w:Block) (a:ℕ):Equiv.Perm (Ring3 q.r) :=
  let u: (Ring3 q.r)ˣ:=ZMod.unitOfCoprime (2^w.t) (Nat.Coprime.pow _ _ (by decide))
  (Units.mulLeft u).trans (Equiv.addLeft ↑(2^(join q w).t*a/3^p.r))
lemma zgk (p l:Block) (a b:ℕ) :
    low p.r ((zx p l (a,b):ℕ):Ring3 (join p l).r)= front p l a:=by
  rw [low,ZMod.val_natCast,front,ZMod.natCast_eq_natCast_iff]
  simp only [zai,pow_add,Nat.ModEq,Nat.mod_mul_right_mod,zx,Nat.add_mul_mod_self_left]
lemma zny (p q w:Block) (a b c:ℕ) :
    block p.r q.r (zx p (join q w) (a,zx q w (b,c)) :
      Ring3 (join p (join q w)).r)= turn p q w a (b:Ring3 q.r):=by
  unfold turn
  simp only [Equiv.trans_apply,show ∀ x y:Ring3 q.r,Equiv.addLeft x y= x+y from fun _ _ => rfl,Units.mulLeft_apply,
    ZMod.coe_unitOfCoprime,← Nat.cast_mul,← Nat.cast_add]
  rw [block,ZMod.val_natCast,ZMod.natCast_eq_natCast_iff]
  simp only [zai,pow_add (3:ℕ),Nat.ModEq,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod]
  simp only [zx,Nat.add_mul_div_left _ _ (by positivity:0<(3:ℕ)^p.r)]
  rw [← add_assoc,Nat.add_mul_mod_self_left]
def prior (p l:Block) (s:Ring3 p.r) :=
  p.alphabet.filter fun a => front p l a= s
lemma zgS (p l:Block) (s:Ring3 p.r) :
    push (low p.r) (law (join p l)) s=((prior p l s).card:ℝ)/size p:=by
  rw [law,proj,zgj,freq,zbd]
  change _/size (join p l)=_
  simp only [Function.comp_apply,zgk,sum_const,nsmul_eq_mul,← mul_sum,sum_boole,
    zaR]
  unfold prior
  have hp:=zv p
  have hl:=zv l
  change size l*_/_=_
  field_simp
lemma zmt (p q w:Block) (s:Ring3 p.r) (x:Ring3 q.r) :
    push (pair (low p.r) (block p.r q.r)) (law (join p (join q w))) (s,x) =
    (∑ a∈ prior p (join q w) s,law q ((turn p q w a).symm x))/size p:=by
  rw [law,proj,zgj,freq,zbd]
  have he (a:ℕ) :
      (∑ u∈(join q w).alphabet,
        if (pair (low p.r) (block p.r q.r) ∘
          (fun z:ℕ => (z:Ring3 (join p (join q w)).r))) (zx p (join q w) (a,u))=(s,x)
        then (1:ℝ) else 0) =
      (if front p (join q w) a= s then law q ((turn p q w a).symm x) else 0) *
        (size q*size w):=by
    rw [zbd]
    simp only [Function.comp_apply,pair,zgk,zny,Prod.mk.injEq,
      ← Equiv.eq_symm_apply]
    by_cases hh:front p (join q w) a= s
    · simp only [hh,true_and,ite_true,sum_const,nsmul_eq_mul,← mul_sum]
      rw [law,proj,freq]
      have hq:=zv q
      change size w*_=_/size q*_
      field_simp
    · simp [hh]
  simp_rw [he]
  rw [← sum_mul,← sum_filter]
  change _/size (join p (join q w))=_
  rw [zaR,zaR]
  unfold prior
  have hp:=zv p
  have hq:=zv q
  have hw:=zv w
  field_simp
lemma zkb (p q w:Block) (s:Ring3 p.r) (x:Ring3 q.r) :
    cond (law (join p (join q w))) (low p.r) (block p.r q.r) s x =
      (∑ a∈ prior p (join q w) s,law q ((turn p q w a).symm x)) /
        ((prior p (join q w) s).card:ℝ):=by
  rw [zc.cond,zmt,zgS,div_div_div_cancel_right₀ (zv p).ne']
lemma zka (p q w:Block) {C:ℝ} (hc:energy q≤ C) :
    AtCost (law (join p (join q w))) p.r q.r C:=by
  intro s hs
  have hp: (prior p (join q w) s).Nonempty:=by
    rw [zgS] at hs
    exact card_pos.mp (Nat.cast_pos.mp ((div_pos_iff_of_pos_right (zv p)).mp hs))
  let E:=fun a => (turn p q w a).symm
  have he:cond (law (join p (join q w))) (low p.r) (block p.r q.r) s =
      fun x => ∑ e,freq (prior p (join q w) s) E e*law q (e x):=by
    funext x
    rw [zkb,zcj _ E (fun e => law q (e x))]
  have ht:=znC (valid q) (by norm_num: (1:ℝ)<2)
    (zdr hp E) id
  rw [he]
  refine le_trans ?_ hc
  change _+_≤ full q.r+log (zh 2 (law q))
  have hl:=(valid _).cond (low p.r) (block p.r q.r) hs
  rw [he] at hl
  exact add_le_add le_rfl (log_le_log (zG hl 2) ht)
end za.zd
end
noncomputable section
namespace za.zd
open zc zc.ModBlock Real Finset
lemma zkO (p:Block):0≤ energy p:=by
  have he:=sum_mul_sq_le_sq_mul_sq univ (law p) (fun _ => (1:ℝ))
  simp only [mul_one,(valid p).total,one_pow,sum_const,card_univ,nsmul_eq_mul,
    ZMod.card,Nat.cast_pow,Nat.cast_ofNat] at he
  have hu: (1:ℝ)≤ zh 2 (law p)*3^p.r:=by
    rw [zbG]
    simpa only [← pow_two] using he
  have hh:=log_nonneg hu
  rw [log_mul (zG (valid p) 2).ne' (by positivity),log_pow,add_comm] at hh
  exact hh
lemma zgd {S:Finset ℕ} {M L:ℕ}
    (h:∀ x∈ S,x≤ M) (g:∀ x∈ S,∀ y∈ S,x ≡ y [MOD L]) :
    (S.card:ℝ)≤1+(M:ℝ)/L:=by
  have he:S.card≤ M/L+1:=by
    rw [← card_range (M/L+1)]
    apply card_le_card_of_injOn (fun x:ℕ => x/L)
    · exact fun x hx => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (h x hx)))
    · intro x hx y hy hxy
      change x/L= y/L at hxy
      have hg:x%L= y%L:=g x hx y hy
      have hy':=Nat.mod_add_div y L
      rw [← hg,← hxy,Nat.mod_add_div] at hy'
      exact hy'
  have hm: (S.card:ℝ)≤((M/L:ℕ):ℝ)+1:=by exact_mod_cast he
  exact hm.trans (by linarith only [Nat.cast_div_le (α:=ℝ) (m:=M) (n:=L)])
variable {M:ℕ} {p q:Block}
lemma ziL (h:∀ x∈ p.alphabet,x≤ M) (x:Ring3 p.r) :
    law p x≤(1+(M:ℝ)/3^p.r)/size p:=by
  rw [law,proj,zlB]
  apply div_le_div_of_nonneg_right _ (zv p).le
  have hh:∀ i∈ p.alphabet.filter (fun i:ℕ => (i:Ring3 p.r)= x),i≤ M :=
    fun _ hi => h _ (mem_filter.mp hi).1
  have hc:=zgd (L:=3^p.r) hh (fun i hi j hj =>
    (ZMod.natCast_eq_natCast_iff _ _ _).mp
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hc
lemma znF (h:∀ x∈ p.alphabet,x≤ M) :
    zh 2 (law p)≤(1+(M:ℝ)/3^p.r)/size p:=by
  rw [zbG]
  refine le_trans (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
    (ziL h x) ((valid p).nonneg x))) ?_
  rw [← sum_mul,(valid p).total,one_mul]
def selected (p q:Block) (y:Ring3 q.r) (a b:ℕ):Prop :=
  (a:Ring3 p.r)= b∧ shift p q (a,b)= y
open scoped Classical in
lemma zqk (h:∀ x∈ p.alphabet,x≤ M) (y:Ring3 q.r) (b:ℕ) :
    (∑ a∈ p.alphabet,if selected p q y a b then (1:ℝ) else 0) ≤
    1+(M:ℝ)/3^(p.r+q.r):=by
  rw [sum_boole]
  let F:=p.alphabet.filter (fun a => selected p q y a b)
  have hh:∀ i∈ F,i≤ M:=fun _ hi => h _ (mem_filter.mp hi).1
  have hg:∀ i∈ F,∀ j∈ F,i ≡ j [MOD 3^(p.r+q.r)]:=by
    intro i hi j hj
    have h₁:selected p q y i b:=(mem_filter.mp hi).2
    have h₂:selected p q y j b:=(mem_filter.mp hj).2
    exact zqr h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using zgd hh hg
lemma znP (h:∀ x∈ p.alphabet,x≤ M) (y:Ring3 q.r) :
    noise p q y≤ size p*(1+(M:ℝ)/3^(p.r+q.r))/pairs p:=by
  classical
  rw [noise,freq]
  apply div_le_div_of_nonneg_right _ (zbJ p).le
  rw [diag,sum_filter,sum_product,sum_comm]
  have he (a b:ℕ) :
      (if (a:Ring3 p.r)= b then if shift p q (a,b)= y then (1:ℝ) else 0 else 0) =
      if selected p q y a b then 1 else 0:=by
    by_cases hh: (a:Ring3 p.r)= b <;> simp [selected,hh]
  simp_rw [he]
  refine le_trans (sum_le_sum fun b _ => zqk h y b) ?_
  rw [sum_const,nsmul_eq_mul]
  exact le_rfl
end za.zd
end
noncomputable section
namespace za.zd
open zc zc.ModBlock Real Finset
def SmallRow (B:ℕ) (p:Block):Prop :=
  p.t≤ B∧∀ x∈ p.alphabet,x≤2^(2*B)
def LongRow (B:ℕ) (p:Block):Prop :=
  p.t≤8*p.r∧2*p.r≤ p.t∧2^p.t≤2^B*p.alphabet.card ∧
    ∀ x∈ p.alphabet,x≤2^p.t
structure Row (B:ℕ) (p:Block):Prop where
  pos:0< p.t
  range:p.r≤ p.t
  form:SmallRow B p∨ LongRow B p
def Good (B:ℕ) (s:List Block):Prop:=∀ p∈ s,Row B p
def sumR (f:Block→ℝ) (s:List Block):=(s.map f).sum
def zT (p:Block):=max (full p.r-log (size p)) 0
def zl (p:Block):=1+log (1+(p.t:ℝ))
def zi (τ δ:ℝ) (p:Block):=zT p+τ*zl p+δ
def zaz (B:ℕ):=(B:ℝ)*log 3+((B:ℝ)+1)*log 2
def cut (m:ℕ) (p:Block):=full (min m p.r)
variable {B:ℕ} {p:Block} {s u:List Block} {f g:Block→ℝ}
@[simp] lemma zeG (f:Block→ℝ):sumR f []=0:=rfl
@[simp] lemma zae (f:Block→ℝ) (p:Block) (s:List Block) :
    sumR f (p::s)= f p+sumR f s:=rfl
@[simp] lemma zH (f:Block→ℝ) (s u:List Block) :
    sumR f (s++u)= sumR f s+sumR f u:=by simp [sumR]
lemma zA (h:∀ a,0≤ f a) (s:List Block):0≤ sumR f s:=by
  induction s with
  | nil => exact le_rfl
  | cons p s ih => exact add_nonneg (h p) ih
lemma zqU (s:List Block) (h:∀ p,f p≤ g p):sumR f s≤ sumR g s:=by
  induction s with
  | nil => exact le_rfl
  | cons p s ih => exact add_le_add (h p) ih
lemma Good.cons (h:Good B (p::s)):Row B p∧ Good B s:=by
  simpa only [Good,List.forall_mem_cons] using h
@[simp] lemma zaa:Good B (s++u)↔ Good B s∧ Good B u:=by
  simp only [Good,List.mem_append]
  grind
lemma Good.nil (B:ℕ):Good B []:=by simp [Good]
lemma zbO (p:Block):0≤ zT p:=le_max_right _ _
lemma zio (p:Block):1≤ zl p :=
  le_add_of_nonneg_right (log_nonneg (by simp))
lemma zP (p:Block):0≤ zl p:=zero_le_one.trans (zio p)
lemma zcU (s:List Block): (s.length:ℝ)≤ sumR zl s:=by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [zae,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [ih,zio p]
lemma zaJ (τ δ:ℝ) (s:List Block) :
    sumR (zi τ δ) s= sumR zT s+τ*sumR zl s+δ*s.length:=by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [zae,zae,zae,ih,List.length_cons,Nat.cast_add,Nat.cast_one,zi]
    ring
lemma zqw (s:List Block) :
    full (pack s).r-log (size (pack s))≤ sumR zT s:=by
  induction s with
  | nil => simp [pack,blank,size]
  | cons p s ih =>
    rw [pack,zai,zaQ,zaR,log_mul (zv _).ne' (zv _).ne',zae]
    linarith only [ih,show full p.r-log (size p)≤ zT p from le_max_left _ _]
lemma zia {τ δ:ℝ} (hτ:0≤τ) (hδ:0≤δ) (p:Block) :
    0≤ zi τ δ p:=add_nonneg
  (add_nonneg (zbO p) (mul_nonneg hτ (zP p))) hδ
lemma zdd (B:ℕ):0≤ zaz B :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (zaU 3).le)
    (mul_nonneg (by positivity) (zaU 2).le)
lemma Row.zaq (h:Row B p):∀ x∈ p.alphabet,x≤2^(p.t+2*B):=by
  intro x hx
  rcases h.form with hs | hl
  · exact (hs.2 x hx).trans (pow_le_pow_right₀ (by decide) (by omega))
  · exact (hl.2.2.2 x hx).trans (pow_le_pow_right₀ (by decide) (by omega))
lemma Row.scale (h:Row B p) :
    2*p.r≤ p.t+2*B∧ p.t≤8*p.r+B∧2^p.t≤2^B*p.alphabet.card:=by
  have hr:=h.range
  rcases h.form with hs | hl
  · have ht:=hs.1
    refine ⟨by omega,by omega,?_⟩
    exact (pow_le_pow_right₀ (by decide) ht).trans
      (Nat.le_mul_of_pos_right _ (card_pos.mpr p.inhabited))
  · exact ⟨hl.2.1.trans (Nat.le_add_right ..),hl.1.trans (Nat.le_add_right ..),hl.2.2.1⟩
lemma Good.scale (h:Good B s) :
    2*(pack s).r≤(pack s).t+2*B*s.length ∧
    (pack s).t≤8*(pack s).r+B*s.length ∧
    2^(pack s).t≤2^(B*s.length)*(pack s).alphabet.card:=by
  induction s with
  | nil => simp [pack,blank]
  | cons p s ih =>
    obtain ⟨hp,hs⟩:=h.cons
    obtain ⟨ht,hr,hc⟩:=ih hs
    obtain ⟨hat,har,hac⟩:=hp.scale
    simp only [pack,zaS,zai,zmr,List.length_cons,Nat.mul_add,Nat.mul_one]
    refine ⟨by omega,by omega,?_⟩
    rw [pow_add,pow_add]
    exact (Nat.mul_le_mul hac hc).trans_eq (by ring)
lemma Good.zaq (h:Good B s) :
    ∀ x∈(pack s).alphabet,x≤2^((pack s).t+(2*B+1)*s.length):=by
  induction s with
  | nil => simp [pack,blank]
  | cons p s ih =>
    obtain ⟨hp,hs⟩:=h.cons
    intro x hx
    rw [pack,zbA] at hx
    obtain ⟨a,ha,b,hb,rfl⟩:=hx
    have h₁:=Nat.mul_le_mul_left (2^(pack s).t) (hp.zaq _ ha)
    have h₂:=Nat.mul_le_mul (show 3^p.r≤2^(p.t+2*B) from by
      refine le_trans ?_ (pow_le_pow_right₀ (by decide:1≤(2:ℕ)) hp.scale.1)
      rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _)
      (ih hs _ hb)
    let N:=p.t+(pack s).t+(2*B+1)*s.length+2*B
    have he: (pack (p::s)).t+(2*B+1)*(p::s).length= N+1:=by
      rw [pack,zaS,List.length_cons]
      unfold N
      ring
    rw [he,pow_succ,mul_two]
    refine Nat.add_le_add (h₁.trans ?_) (h₂.trans ?_)
    · rw [← pow_add]
      apply pow_le_pow_right₀ (by decide)
      unfold N
      omega
    · rw [← pow_add]
      exact le_of_eq (congrArg ((2:ℕ)^·) (by unfold N; ring))
end za.zd
end
noncomputable section
namespace za.zd
open zc zc.ModBlock Real Finset
def tower (B:ℕ) (s:List Block):=(pack s).t+(2*B+1)*s.length
def strength (B:ℕ) (s:List Block) (q:Block) :=
  energy (pack s)+log (size (pack s))-full (pack s).r -
  log (1+2^(tower B s)/(3:ℝ)^((pack s).r+q.r))
def net (B:ℕ):=(3*(B:ℝ)+1)*log 2
variable {B:ℕ} {p:Block} {s:List Block}
lemma Row.zbb (h:Row B p):energy p≤ zaz B:=by
  rcases h.form with hs | hl
  · refine (zfS p).trans ((zaD (h.range.trans hs.1)).trans ?_)
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (zaU 2).le)
  have h₁:=znF hl.2.2.2
  push_cast at h₁
  have h₂: (3:ℝ)^p.r≤2^p.t:=by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num: (1:ℝ)≤2) hl.2.1)
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h₃: (2:ℝ)^p.t≤2^B*size p:=by
    unfold size
    exact_mod_cast hl.2.2.1
  have h₄: (3:ℝ)^p.r*zh 2 (law p)≤2^(B+1):=by
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
    have hp:=zv p
    rw [pow_succ,← mul_div_assoc,div_le_iff₀ hp,mul_add,mul_div_cancel₀ _ (by positivity)]
    linarith only [h₂,h₃]
  have h₅:=log_le_log (mul_pos (by positivity) (zG (valid p) 2)) h₄
  rw [log_mul (by positivity) (zG (valid p) 2).ne',log_pow,log_pow] at h₅
  push_cast at h₅
  exact h₅.trans (le_add_of_nonneg_left (zaE B))
lemma Good.zbb (h:Good B s):energy (pack s)≤ zaz B*s.length:=by
  induction s with
  | nil => simp [pack]
  | cons p s ih =>
    have hp:=h.cons
    rw [pack,List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm _ (zaz B)]
    exact (zfR ..).trans (add_le_add hp.1.zbb (ih hp.2))
lemma Good.znR (h:Good B s) (q:Block) (y:Ring3 q.r) :
    noise (pack s) q y≤ exp (-strength B s q):=by
  have hc:=znP h.zaq y
  push_cast at hc
  refine hc.trans ?_
  have hs:=zv (pack s)
  have hp:=zbJ (pack s)
  rw [← log_le_iff_le_exp (by positivity),log_div (by positivity) hp.ne',
    log_mul hs.ne' (by positivity),strength,zdo,tower]
  exact le_of_eq (by ring)
lemma Good.zmX (h:Good B s) :
    (pack s).t*log (2:ℝ)≤(B:ℝ)*s.length*log 2+log (size (pack s)):=by
  have hg: (2:ℝ)^(pack s).t≤2^(B*s.length)*size (pack s):=by
    unfold size
    exact_mod_cast h.scale.2.2
  have hh:=log_le_log (by positivity) hg
  rw [log_pow,log_mul (by positivity) (zv _).ne',log_pow,Nat.cast_mul] at hh
  exact hh
lemma zrf {r k:ℕ} (h:4*k≤ r): (3:ℝ)^(r+k)≤2^(2*r):=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le h
  rw [show 4*k+j+k=5*k+j by omega,show 2*(4*k+j)=8*k+2*j by omega,pow_add,pow_add,
    pow_mul,pow_mul,pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)
lemma Good.thin (h:Good B s) (q:Block) (hr:4*q.r≤(pack s).r) :
    full q.r-strength B s q≤ net B*s.length+log 2:=by
  let r:=(pack s).r
  let L:=(3:ℝ)^(r+q.r)
  let M:=(2:ℝ)^tower B s
  have hh:2*r≤ tower B s:=by
    unfold tower r
    exact h.scale.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have he:L≤ M:=(zrf hr).trans (pow_le_pow_right₀ (by norm_num) hh)
  have hl:0< L:=by unfold L; positivity
  have hm:0< M:=by unfold M; positivity
  have hx:log (1+M/L)≤ log 2+(tower B s:ℝ)*log 2-full r-full q.r:=by
    have h₁:1≤ M/L:=(one_le_div hl).mpr he
    have h₂:=log_le_log (show 0<1+M/L by positivity)
      (show 1+M/L≤2*(M/L) by linarith only [h₁])
    rw [log_mul (by norm_num) (by positivity),log_div hm.ne' hl.ne'] at h₂
    unfold L M at h₂ ⊢
    rw [log_pow,log_pow,Nat.cast_add] at h₂
    unfold full
    linarith only [h₂]
  unfold M L r tower full at hx
  push_cast at hx
  unfold strength net tower full
  linarith only [hx,h.zmX,zkO (pack s)]
lemma zbm (B:ℕ) (s:List Block) (q:Block)
    (hr: (tower B s:ℝ)*log 2≤ full q.r) :
    energy (pack s)-sumR zT s-log 2≤ strength B s q:=by
  have h₁: (2:ℝ)^(tower B s)≤3^q.r:=by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    exact hr
  have h₂: (2:ℝ)^tower B s/3^((pack s).r+q.r)≤1 :=
    (div_le_one (by positivity)).mpr
      (h₁.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left ..)))
  have h₃:=log_le_log
    (show 0<1+(2:ℝ)^tower B s/3^((pack s).r+q.r) by positivity)
    (show 1+(2:ℝ)^tower B s/3^((pack s).r+q.r)≤2 by linarith only [h₂])
  unfold strength
  linarith only [h₃,zqw s]
end za.zd
end
noncomputable section
namespace za.zd
open zc zc.ModBlock Real Finset
abbrev Rows:=List Block
def slice (s:Rows) (i l:ℕ):=(s.drop i).take l
def steps (f:Block→ℝ) (s:Rows) (i:ℕ):=sumR f (s.take i)
def clock (s:Rows) (i:ℕ):=(pack (s.take i)).r
def zfY (m:ℕ) (s:Rows) (i:ℕ):=min m (span (clock s) i 1)
def zaq (m:ℕ):=full m+1
variable {B m i l:ℕ} {s:Rows} {f:Block→ℝ} {τ δ:ℝ}
lemma zgx (m:ℕ):0< zaq m :=
  add_pos_of_nonneg_of_pos (zaE _) one_pos
lemma zez (h:i+l≤ s.length): (slice s i l).length= l:=by
  rw [slice,List.length_take,List.length_drop,min_eq_left (by omega)]
lemma zhQ (s:Rows) (i l:ℕ) :
    s.take i ++ (slice s i l ++ s.drop (i+l))= s:=by
  rw [← List.append_assoc,slice,← List.take_add,List.take_append_drop]
lemma Good.slice (h:Good B s) (i l:ℕ):Good B (zd.slice s i l):=by
  have he:=h
  rw [← zhQ s i l,zaa,zaa] at he
  exact he.2.1
lemma zbP (f:Block→ℝ) (s:Rows) (i l:ℕ) :
    diff (steps f s) i l= sumR f (slice s i l):=by
  simp only [diff,steps,List.take_add,zH,slice,add_sub_cancel_left]
@[simp] lemma zeF (f:Block→ℝ) (s:Rows):steps f s 0=0:=by simp [steps]
@[simp] lemma zqO (f:Block→ℝ) (s:Rows) :
    steps f s s.length= sumR f s:=by simp [steps]
lemma zhV (hf:∀ a,0≤ f a) (s:Rows):Monotone (steps f s):=by
  intro i j hij
  obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le hij
  exact sub_nonneg.mp ((zA hf _).trans_eq (zbP f s i l).symm)
lemma zjH (s:Rows):Monotone (clock s):=by
  intro i j hij
  obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le hij
  simp only [clock,List.take_add,zau,zai]
  exact Nat.le_add_right ..
lemma zeB (s:Rows) (i l:ℕ) :
    span (clock s) i l=(pack (slice s i l)).r:=by
  simp only [span,clock,List.take_add,slice,zau,zai,Nat.add_sub_cancel_left]
lemma zhU (s:Rows) (i l:ℕ) {C:ℝ} (hc:energy (pack (slice s i l))≤ C) :
    AtCost (law (pack s)) (clock s i) (span (clock s) i l) C:=by
  have he:pack s= join (pack (s.take i)) (join (pack (slice s i l))
      (pack (s.drop (i+l)))):=by
    rw [← zau,← zau,zhQ]
  rw [he,clock,zeB]
  exact zka _ _ _ hc
lemma Good.profile (h:Good B s) (m:ℕ) (hτ:0≤τ) (hδ:0≤δ) :
    zag (law (pack s)) s.length (clock s) (zfY m s) (steps (zi τ δ) s)
      (steps zl s) (steps (cut m) s) (zaz B) (zd.zaq m):=by
  refine ⟨valid _,zjH _,rfl,by simp [clock],zeF ..,
    zhV (zia hτ hδ) _,zeF ..,zhV zP _,
    zeF ..,?_,?_⟩
  · intro i hi
    have hh:zd.slice s i 1 = [s[i]]:=by rw [zd.slice,List.drop_eq_getElem_cons hi,List.take_succ_cons,List.take_zero]
    refine ⟨min_le_right ..,?_,add_le_add (zaD (min_le_left ..)) le_rfl⟩
    rw [zfY,zeB,zbP,hh,zbI,zae,zeG,add_zero,cut]
  · intro i t ht
    apply zhU
    simpa only [zez ht] using (h.slice i t).zbb
lemma Good.r_le (h:Good B s): (pack s).r≤(pack s).t:=by
  induction s with
  | nil => exact le_rfl
  | cons b s ih => exact Nat.add_le_add h.cons.1.range (ih h.cons.2)
lemma zgP (s:Rows):log (1+((pack s).t:ℝ))≤ sumR zl s:=by
  induction s with
  | nil => simp [pack,blank]
  | cons b s ih =>
    rw [pack,zaS,Nat.cast_add,zae,zl]
    have he:1+((b.t:ℝ)+(pack s).t)≤(1+(b.t:ℝ))*(1+((pack s).t:ℝ)):=by
      linarith only [show 0≤(b.t:ℝ)*(pack s).t by positivity]
    have ht:=log_le_log (by positivity) he
    rw [log_mul (by positivity) (by positivity)] at ht
    linarith only [ht,ih]
end za.zd
end
noncomputable section
namespace za.zd
open zc zc.ModBlock Real Finset
def F (s:Rows):=energy (pack s)
def Pace (B:ℕ) (a:Block→ℝ):Prop :=
  ∀ η:ℝ,0<η→∃ C:ℝ,0≤ C∧∀ s,Good B s →
    F s≤ sumR a s+η*s.length+C
def regime (B m:ℕ) (a:Block→ℝ) (α D:ℝ):Prop :=
  ∀ s t,Good B s→ Good B t →
    sumR (cut m) t≤ full (pack t).r-strength B s (pack t) +
      α*(t.length+sumR zl t) +
      D*(1+2*(F s+F t-F (s++t))+max (sumR a t-F t) 0)
variable {B m l K:ℕ} {τ δ α η γ C:ℝ} {s t:Rows}
@[simp] lemma F_nil:F []=0:=by simp [F,pack]
lemma zeP (s t:Rows):F (s++t)≤ F s+F t:=by
  rw [F,zau]
  exact zfR _ _
lemma znb (M C γ α δ:ℝ) (hγ:0<γ) (hα:0<α)
    (hδ:γ*M<δ) :
    ∃ l:ℕ,0< l∧ M+γ*l*M≤δ*l∧ C≤γ*l*(α/4):=by
  obtain ⟨l,hl⟩:=exists_nat_gt (max 0 (max (M/(δ-γ*M)) (C/(γ*(α/4)))))
  have h₀:=(le_max_left _ _).trans_lt hl
  have h₁:=(le_max_left _ _).trans ((le_max_right _ _).trans hl.le)
  have h₂:=(le_max_right _ _).trans ((le_max_right _ _).trans hl.le)
  exact ⟨l,Nat.cast_pos.mp h₀,by linarith only [(div_le_iff₀ (by linarith only [hδ])).mp h₁],
    by linarith only [(div_le_iff₀ (by positivity)).mp h₂]⟩
lemma zrM (M:ℝ) (l:ℕ) (hα:0<α) :
    ∃ K:ℕ,∀ (s:Rows),Good B s→ K<(pack s).r →
      l*M≤α*sumR zl s:=by
  obtain ⟨K,hK⟩:=exists_nat_gt (exp (l*M/α))
  refine ⟨K,?_⟩
  intro s hs hr
  have he:exp (l*M/α)≤1+((pack s).t:ℝ):=hK.le.trans
    ((Nat.cast_le.mpr (hr.le.trans hs.r_le)).trans (by simp))
  rw [mul_comm α,← div_le_iff₀ hα]
  exact ((le_log_iff_exp_le (by positivity)).mpr he).trans (zgP s)
lemma zjT (hτ:0≤τ) (hδ:0<δ) (hα:0<α)
    (hP:Pace B (zi τ δ)) (m:ℕ) :
    ∃ (l K:ℕ) (γ:ℝ),0<γ∧∀ s,Good B s →
      Pricing (law (pack s)) s.length l K (clock s) (steps (zi τ δ) s)
        (steps zl s) (zaq m) α γ:=by
  let γ:=δ/2/zaq m
  have hM:=zgx m
  have hg:0<γ:=by unfold γ; positivity
  have hgm:γ*zaq m<δ:=by
    unfold γ
    rw [div_mul_cancel₀ _ hM.ne']
    exact half_lt_self hδ
  obtain ⟨C,_,hc⟩:=hP (γ*(α/4)) (by positivity)
  obtain ⟨l,hl,hm,hc'⟩:=znb _ C _ _ _ hg hα hgm
  obtain ⟨K,hK⟩:=zrM (B:=B) (zaq m) l hα
  refine ⟨l,K,γ,hg,?_⟩
  intro s hs
  refine ⟨hl,?_,?_,?_⟩
  · intro i hi
    rw [zbP,zaJ,zez hi]
    exact hm.trans (le_add_of_nonneg_left
      (add_nonneg (zA zbO _)
      (mul_nonneg hτ (zA zP _))))
  · intro i hi
    apply zhU
    rw [zbP]
    have hh:=hc _ (hs.slice i l)
    rw [zez hi] at hh
    unfold F at hh
    linarith only [hh,hc']
  · intro i hi hu
    rw [zeB] at hu
    rw [zbP]
    exact hK _ (hs.slice i l) hu
lemma zij (hτ:0≤τ) (hδ:0<δ) (hα:0<α)
    (hP:Pace B (zi τ δ)) (m:ℕ) :
    ∃ D,0< D∧ regime B m (zi τ δ) α D:=by
  obtain ⟨l,K,γ,hγ,hg⟩:=zjT hτ hδ hα hP m
  obtain ⟨T,hT,hr⟩:=zrB K (half_pos hα)
  have hM:=zgx m
  have hB:=zdd B
  have he:=zkU hB hM hγ hT l
  refine ⟨_,he,?_⟩
  intro s t hs ht
  have hh:=(ht.profile m hτ hδ.le).noise (hg _ ht)
    hα hγ hT hM hB hr (zdQ _ _) (hs.znR (pack t))
  simp only [zqO] at hh
  apply hh.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ he.le
  have hl:=zfQ (pack s) (pack t)
  rw [← zau] at hl
  exact add_le_add (add_le_add le_rfl hl) le_rfl
end za.zd
end
noncomputable section
namespace za.zd
open Real
def slack (a:Block→ℝ) (η K:ℝ) (s:Rows) :=
  sumR a s+η*s.length+K-F s
def Covers (B:ℕ) (a:Block→ℝ) (η K:ℝ):Prop :=
  ∀ s,Good B s→0≤ slack a η K s
structure LimitCase (B:ℕ) (τ δ:ℝ) (s:ℕ→ Rows):Prop where
  tax:0<τ
  gain:0<δ
  pace:Pace B (zi τ δ)
  length:∀ n,(s n).length= n
  good:∀ n,Good B (s n)
  large:∀ n,sumR (zi τ δ) (s n)≤ F (s n)+1
def rowsR (s:Rows):=(pack s).r
def rowsT (s:Rows):=(pack s).t
@[simp] lemma zhy:rowsR []=0:=rfl
@[simp] lemma zsa:rowsT []=0:=rfl
@[simp] lemma zbM (p:Block) (s:Rows):rowsR (p::s)= p.r+rowsR s:=rfl
@[simp] lemma zeu (s t:Rows):rowsR (s++t)= rowsR s+rowsR t:=by simp [rowsR]
@[simp] lemma zpR (s t:Rows):rowsT (s++t)= rowsT s+rowsT t:=by simp [rowsT]
variable {B m:ℕ} {a:Block→ℝ} {η K α D τ δ:ℝ} {s t u v:Rows}
lemma Pace.covers (h:Pace B a) (hη:0<η) :
    ∃ K:ℝ,0≤ K∧ Covers B a η K:=by
  obtain ⟨K,hK,hk⟩:=h η hη
  exact ⟨K,hK,fun s hs => sub_nonneg.mpr (hk s hs)⟩
lemma zhP (a:Block→ℝ) (η K:ℝ) (s t:Rows) :
    slack a η K s+slack a η K t+(F s+F t-F (s++t)) =
    slack a η K (s++t)+K:=by
  simp only [slack,zH,List.length_append,Nat.cast_add]
  ring
lemma zcN (a:Block→ℝ) (η K:ℝ) (s t:Rows) :
    slack a η K s+slack a η K t≤ slack a η K (s++t)+K:=by
  linarith only [zhP a η K s t,zeP s t]
lemma Covers.front (h:Covers B a η K) (ht:Good B t) (s:Rows) :
    slack a η K s≤ slack a η K (s++t)+K:=by
  linarith only [h t ht,zcN a η K s t]
lemma Covers.back (h:Covers B a η K) (hs:Good B s) (t:Rows) :
    slack a η K t≤ slack a η K (s++t)+K:=by
  linarith only [h s hs,zcN a η K s t]
lemma Covers.zms (h:Covers B a η K) (hs:Good B s) (ht:Good B t) :
    F s+F t-F (s++t)≤ slack a η K (s++t)+K:=by
  linarith only [h s hs,h t ht,zhP a η K s t]
lemma departure (hη:0≤η) (hK:0≤ K) (s:Rows) (a:Block→ℝ) :
    sumR a s-F s≤ slack a η K s:=by
  unfold slack
  linarith only [hK,mul_nonneg hη (Nat.cast_nonneg s.length)]
lemma Covers.zfV (h:Covers B a η K) (hη:0≤η) (hK:0≤ K)
    (hr:regime B m a α D) (hD:0≤ D) (hs:Good B s) (ht:Good B t) :
    sumR (cut m) t≤ full (pack t).r-strength B s (pack t) +
      α*(t.length+sumR zl t) +
      D*(1+3*(slack a η K (s++t)+K)):=by
  refine (hr s t hs ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hD))
  have hx:=(max_le (departure hη hK t a) (h _ ht)).trans (h.back hs t)
  linarith only [h.zms hs ht,hx]
lemma zdk (m:ℕ) (s:Rows):sumR (cut m) s≤ full (rowsR s):=by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [zae,zbM,zaQ]
    exact add_le_add (zaD (min_le_right ..)) ih
lemma zfE {m M:ℕ} (hm:m≤ M) (s:Rows) :
    sumR (cut m) s≤ sumR (cut M) s :=
  zqU s (fun _ => zaD (min_le_min hm le_rfl))
lemma zkq {M:ℕ} (h:sumR (cut M) s< full M) :
    sumR (cut M) s= full (rowsR s):=by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [zae,cut] at h
    have hu:=zA (fun b => zaE (min M b.r)) s
    change 0≤ sumR (cut M) s at hu
    have hk:p.r< M:=by
      by_contra! hh
      rw [min_eq_left hh] at h
      linarith only [h,hu]
    rw [zae,zbM,zaQ,cut,min_eq_right hk.le,
      ih (by linarith only [h,zaE (min M p.r)])]
lemma LimitCase.global {s:ℕ→ Rows} (h:LimitCase B τ δ s)
    (η K:ℝ) (n:ℕ):slack (zi τ δ) η K (s n)≤1+η*n+K:=by
  rw [slack,h.length]
  linarith only [h.large n]
end za.zd
end
noncomputable section
namespace za.zd
open zc Real
inductive Chunk (R:ℕ):Rows→ Prop where
  | short {s:Rows}:rowsR s< R→ Chunk R s
  | last {s:Rows} (b:Block):rowsR s< R→ Chunk R (s ++ [b])
inductive Packet (R:ℕ):ℕ→ Rows→ Prop where
  | nil:Packet R 0 []
  | cons {k:ℕ} {s t:Rows}:Chunk R s→ Packet R k t→ Packet R (k+1) (s++t)
variable {R k m:ℕ} {s t:Rows}
lemma zlk (s:Rows) {R:ℕ} (hR:0< R) (h:R≤ rowsR s) :
    ∃ t b u,s= t++[b]++u∧ rowsR t< R∧ R≤ rowsR (t++[b]):=by
  induction s generalizing R with
  | nil => simp only [zhy] at h; omega
  | cons a s ih =>
    by_cases ha:R≤ a.r
    · exact ⟨[],a,s,rfl,hR,by simpa using ha⟩
    rw [zbM] at h
    obtain ⟨t,b,u,rfl,ht,hb⟩ :=
      ih (R:=R-a.r) (by omega) (by omega)
    exact ⟨a::t,b,u,rfl,by rw [zbM]; omega,
      by rw [List.cons_append,zbM]; omega⟩
lemma zhb (hR:0< R) (k:ℕ) (s:Rows) :
    ∃ t u,s= t++u∧ Packet R k t∧(u=[]∨ k*R≤ rowsR t):=by
  induction k generalizing s with
  | zero => exact ⟨[],s,rfl,.nil,Or.inr (by simp)⟩
  | succ k ih =>
    by_cases h:R≤ rowsR s
    · obtain ⟨t,b,u,rfl,ht,hb⟩:=zlk s hR h
      obtain ⟨v,z,rfl,hv,hz⟩:=ih u
      refine ⟨t++[b]++v,z,(List.append_assoc ..).symm,
        .cons (.last b ht) hv,hz.imp_right ?_⟩
      intro hz
      rw [zeu,Nat.succ_mul]
      omega
    · obtain ⟨t,u,he,ht,_⟩:=ih []
      obtain ⟨rfl,rfl⟩:=List.append_eq_nil_iff.mp he.symm
      exact ⟨s++[],[],by simp,.cons (.short (lt_of_not_ge h)) ht,Or.inl rfl⟩
lemma Chunk.bound (h:Chunk R s) (m:ℕ) :
    sumR (cut m) s≤ full R+full m:=by
  cases h with
  | short hs => exact (zdk _ _).trans ((zaD hs.le).trans
      (le_add_of_nonneg_right (zaE _)))
  | @last t b hs =>
    rw [zH,zae,zeG,add_zero]
    exact add_le_add ((zdk _ _).trans (zaD hs.le)) (zaD (min_le_left ..))
lemma Packet.bound (h:Packet R k s) (m:ℕ) :
    sumR (cut m) s≤ k*(full R+full m):=by
  induction h with
  | nil => simp
  | cons hc _ ih =>
    rw [zH,Nat.cast_succ,add_mul,one_mul,add_comm (_*_)]
    exact add_le_add (hc.bound m) ih
def rowRate (B:ℕ):=net B+2
def fixed (m:ℕ) (D K:ℝ):=log 2+full m+D*(1+6*K)
variable {B:ℕ} {a:Block→ℝ} {η K D:ℝ}
lemma zcx (B:ℕ):0≤ net B :=
  mul_nonneg (by positivity) (zaU 2).le
lemma zaO (m:ℕ) (hD:0≤ D) (hK:0≤ K):0≤ fixed m D K :=
  add_nonneg (add_nonneg (zaU 2).le (zaE _))
    (mul_nonneg hD (by positivity))
lemma zes (B:ℕ):0< rowRate B:=by
  unfold rowRate
  linarith only [zcx B]
lemma Covers.chunk (hc:Covers B a η K) (hη:0≤η) (hK:0≤ K)
    (hr:regime B m a 1 D) (hD:0≤ D)
    (hs:Good B s) (ht:Good B t)
    (hR:4*R≤ rowsR s) (h:Chunk R t) :
    sumR (cut m) t≤ rowRate B*sumR zl (s++t) +
      3*D*slack a η K (s++t)+fixed m D K:=by
  have H (u v:Rows) (hu:rowsR u< R) (hg:Good B (u++v))
      (hv:sumR (cut m) v≤ full m) :
      sumR (cut m) (u++v)≤ rowRate B*sumR zl (s++(u++v)) +
         3*D*slack a η K (s++(u++v))+fixed m D K:=by
    obtain ⟨hu',hv'⟩:=zaa.mp hg
    have he:=hc.zfV hη hK hr hD hs hu'
    have hh:=hs.thin (pack u) (show 4*rowsR u≤ rowsR s by omega)
    have h₁:=mul_le_mul_of_nonneg_left (zcU s) (zcx B)
    have h₂:=mul_le_mul_of_nonneg_left (hc.front hv' (s++u)) hD
    rw [List.append_assoc] at h₂
    rw [zH,zH,zH]
    unfold rowRate fixed
    have hn:=zA zP v
    have hn':=zA zP u
    linarith only [he,hh,h₁,h₂,hv,zcU u,hn,
      mul_nonneg (zcx B) hn,mul_nonneg (zcx B) hn',
      zA zP s]
  cases h with
  | short hu =>
    simpa using H _ [] hu (by simpa using ht) (by simpa using zaE m)
  | last b hu =>
    exact H _ [b] hu ht (by rw [zae,zeG,add_zero]; exact zaD (min_le_left ..))
end za.zd
end
noncomputable section
namespace za.zd
open zc Real
def single (B:ℕ):=4*rowRate B+1
def perPacket (m:ℕ) (D K:ℝ):=4*fixed m D K+24*D*K
variable {B m R k:ℕ} {a:Block→ℝ} {η K D:ℝ} {s t:Rows}
lemma zey (B:ℕ):0< single B:=by
  have:=zes B
  unfold single
  positivity
lemma zoq (m:ℕ) (hD:0≤ D) (hK:0≤ K):0≤ perPacket m D K:=by
  have:=zaO m hD hK
  unfold perPacket
  positivity
lemma Covers.zoe (hc:Covers B a η K) (hη:0≤η) (hK:0≤ K)
    (hr:regime B m a 1 D) (hD:0≤ D)
    (hs:Good B s) (ht:Good B t)
    (hR:4*R≤ rowsR s) (h:Packet R k t) :
    sumR (cut m) t≤ k*(rowRate B*sumR zl (s++t) +
      3*D*slack a η K (s++t)+fixed m D K+3*D*K):=by
  induction h generalizing s with
  | nil => simp
  | @cons k t u h _ ih =>
    obtain ⟨ht,hu⟩:=zaa.mp ht
    have he:=ih (s:=s++t) (zaa.mpr ⟨hs,ht⟩) hu
      (by rw [zeu]; omega)
    have hh:=hc.chunk hη hK hr hD hs ht hR h
    rw [List.append_assoc] at he
    rw [zH,Nat.cast_succ,add_mul,one_mul,add_comm (_*_)]
    refine add_le_add (hh.trans ?_) he
    rw [← List.append_assoc,zH zl (s++t)]
    linarith only [mul_nonneg (zes B).le (zA zP u),
      mul_le_mul_of_nonneg_left (hc.front hu (s++t)) hD]
lemma Covers.four (hc:Covers B a η K) (hη:0≤η) (hK:0≤ K)
    (hr:regime B m a 1 D) (hD:0≤ D)
    (hs:Good B s) (ht:Good B t)
    (hR:4*R≤ rowsR s) (h:Packet R 4 t) :
    sumR (cut m) t≤4*rowRate B*(sumR zl s+sumR zl t) +
      12*D*slack a η K (s++t)+4*fixed m D K+12*D*K:=by
  have he:=hc.zoe hη hK hr hD hs ht hR h
  rw [zH] at he
  push_cast at he
  linarith only [he]
lemma Covers.chain {s t:Rows} (hc:Covers B a η K) (hη:0≤η) (hK:0≤ K)
    (hr:regime B m a 1 D) (hD:0≤ D)
    (hR:0< R) (hpay:perPacket m D K≤ log (1+(R:ℝ)))
    (hs:Good B s) (ht:Good B t) (hx:4*R≤ rowsR s) :
    sumR (cut m) t≤ single B*(sumR zl s+2*sumR zl t) +
      12*D*(slack a η K (s++t)+slack a η K t)+perPacket m D K:=by
  obtain ⟨u,v,rfl,hp,hv⟩:=zhb hR 4 t
  obtain ⟨hu,hv'⟩:=zaa.mp ht
  have hh:=hc.four hη hK hr hD hs hu hx hp
  have hsw:=zA zP s
  have huw:=zA zP u
  rcases hv with rfl | hv
  · rw [List.append_nil]
    unfold single perPacket
    linarith only [hh,hsw,huw,mul_nonneg hD (hc u hu),mul_nonneg hD hK,
      mul_nonneg (zes B).le huw]
  have hu₀:0< u.length:=by
    by_contra! he
    have he':u = []:=List.length_eq_zero_iff.mp (by omega)
    rw [he',zhy] at hv
    omega
  have hvec:v.length<(u++v).length:=by rw [List.length_append]; omega
  have hi:=Covers.chain hc hη hK hr hD hR hpay hu hv' hv
  have hw:perPacket m D K≤ sumR zl u:=by
    refine hpay.trans (le_trans (log_le_log (by positivity) ?_) (zgP u))
    exact add_le_add le_rfl (Nat.cast_le.mpr ((show R≤ rowsR u by omega).trans hu.r_le))
  have hl:=mul_le_mul_of_nonneg_left (zcN a η K (s++u) v) hD
  rw [List.append_assoc] at hl
  rw [zH,zH]
  unfold single perPacket at hi hw ⊢
  linarith only [hi,hw,hl,hh,hsw,huw]
termination_by t.length
decreasing_by simp_all only [List.length_append]
lemma Covers.zrp (hc:Covers B a η K) (hη:0≤η) (hK:0≤ K)
    (hr:regime B m a 1 D) (hD:0≤ D)
    (hR:0< R) (hpay:perPacket m D K≤ log (1+(R:ℝ)))
    (hs:Good B s) :
    sumR (cut m) s≤2*single B*sumR zl s+24*D*slack a η K s +
      (perPacket m D K+12*D*K+4*(full R+full m)):=by
  obtain ⟨u,v,rfl,hp,hv⟩:=zhb hR 4 s
  obtain ⟨hu,hv'⟩:=zaa.mp hs
  have hh:=hp.bound m
  push_cast at hh
  have hw:=mul_nonneg (zey B).le (zA zP u)
  rcases hv with rfl | hv
  · rw [List.append_nil]
    linarith only [hh,hw,mul_nonneg hD (hc u hu),mul_nonneg hD hK,zoq m hD hK]
  have hi:=hc.chain hη hK hr hD hR hpay hu hv' hv
  rw [zH,zH]
  linarith only [hh,hw,hi,mul_le_mul_of_nonneg_left (hc.back hu v) hD]
end za.zd
end
noncomputable section
namespace za.zd
open zc Real Filter
def wRate (B:ℕ) (τ:ℝ):=(zaz B+1)/τ
def cRate (B:ℕ) (τ:ℝ):=2*single B*wRate B τ+2
lemma zcT (B:ℕ) {τ:ℝ} (hτ:0<τ):0< wRate B τ :=
  div_pos (add_pos_of_nonneg_of_pos (zdd B) one_pos) hτ
lemma zdc (B:ℕ) {τ:ℝ} (hτ:0<τ):0< cRate B τ:=by
  have:=zey B
  have:=zcT B hτ
  unfold cRate
  positivity
lemma zaT (C:ℝ) {u:ℝ} (hu:0< u) :
    ∀ᶠ n:ℕ in atTop,C≤ u*n:=by
  obtain ⟨N,hN⟩:=exists_nat_gt (C/u)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [mul_comm,← div_le_iff₀ hu]
  exact hN.le.trans (Nat.cast_le.mpr hn)
lemma zmW (C:ℝ):∃ N:ℕ,0< N∧ C≤ log (1+(N:ℝ)):=by
  obtain ⟨N,hN⟩:=exists_nat_gt (exp C)
  exact ⟨N,Nat.cast_pos.mp ((exp_pos _).trans hN),
    (le_log_iff_exp_le (by positivity)).mpr (hN.le.trans (by simp))⟩
variable {B:ℕ} {τ δ:ℝ} {s:ℕ→ Rows}
lemma LimitCase.zin (h:LimitCase B τ δ s) :
    ∀ᶠ n in atTop,sumR zl (s n)≤ wRate B τ*n:=by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hl:=h.large n
  have hu:=(h.good n).zbb
  rw [zaJ,h.length] at hl
  rw [h.length] at hu
  rw [wRate,div_mul_eq_mul_div,le_div_iff₀ h.tax]
  have hn': (1:ℝ)≤ n:=by exact_mod_cast hn
  change F (s n)≤_ at hu
  linarith only [hn',hu,hl,zA zbO (s n),
    mul_nonneg h.gain.le (Nat.cast_nonneg n)]
lemma LimitCase.zii (h:LimitCase B τ δ s) (m:ℕ) :
    ∀ᶠ n in atTop,sumR (cut m) (s n)≤ cRate B τ*n:=by
  obtain ⟨D,hD,hr⟩:=zij h.tax.le h.gain zero_lt_one h.pace m
  let η:=1/(24*D)
  have hη:0<η:=by unfold η; positivity
  obtain ⟨K,hK,hc⟩:=h.pace.covers hη
  obtain ⟨R,hR,hpay⟩:=zmW (perPacket m D K)
  let C:=perPacket m D K+12*D*K+4*(full R+full m)
  have ht:=zaT (24*D*(1+K)+C) (u:=1) one_pos
  filter_upwards [ht,h.zin] with n hn hw
  have hh:=hc.zrp hη.le hK hr hD.le hR hpay (h.good n)
  have hg:=mul_le_mul_of_nonneg_left (h.global η K n) (by positivity:0≤24*D)
  have hs:=mul_le_mul_of_nonneg_left hw (by have:=zey B; positivity :
    0≤2*single B)
  have he:24*D*η*n=(n:ℝ):=by
    unfold η
    field_simp
  unfold C at hn
  unfold cRate
  linarith only [hh,hg,hs,he,hn]
end za.zd
end
noncomputable section
namespace za.zd
open zc Real Finset
lemma logThree:0< log 3:=log_pos (by norm_num)
lemma logTwo:0< log 2:=log_pos (by norm_num)
lemma zlg {J L:ℕ} (hj:0< J) (s:Rows) (hl:J*L≤ s.length)
    (U:ℝ) (hu: (rowsT s:ℝ)≤ J*U) :
    ∃ a p t:Rows,s= a++p++t∧ p.length= L∧(rowsT p:ℝ)≤ U ∧
      s.length≤ J*L+t.length:=by
  induction J generalizing s with
  | zero => omega
  | succ J ih =>
    rw [Nat.succ_mul] at hl
    let p:=s.take L
    let u:=s.drop L
    have he:s= p++u:=(List.take_append_drop ..).symm
    have hp:p.length= L:=by unfold p; rw [List.length_take,min_eq_left (by omega)]
    have hs:s.length= L+u.length:=by rw [he,List.length_append,hp]
    rw [he,zpR,Nat.cast_add,Nat.cast_succ] at hu
    by_cases h: (rowsT p:ℝ)≤ U
    · exact ⟨[],p,u,he,hp,h,by rw [Nat.succ_mul]; omega⟩
    have hv:0< J:=by
      by_contra! hz
      have he':J=0:=Nat.eq_zero_of_le_zero hz
      rw [he',Nat.cast_zero] at hu
      linarith only [h,hu,Nat.cast_nonneg (α:=ℝ) (rowsT u)]
    obtain ⟨a,q,t,hu',hq,ht,hr⟩:=ih hv u (by omega) (by linarith only [hu,h])
    exact ⟨p++a,q,t,by rw [he,hu']; simp,hq,ht,by rw [Nat.succ_mul]; omega⟩
def timeRate (B:ℕ) (A:ℝ):=8*(A/log 3)+B
lemma zrk {B:ℕ} {A:ℝ} {s:Rows} (hs:Good B s)
    (hc:full (rowsR s)≤ A*s.length) :
    (rowsT s:ℝ)≤ timeRate B A*s.length:=by
  have hr: (rowsT s:ℝ)≤8*(rowsR s:ℝ)+B*(s.length:ℝ):=by exact_mod_cast hs.scale.2.1
  have hl: (rowsR s:ℝ)≤ A/log 3*s.length:=by
    rw [div_mul_eq_mul_div,le_div_iff₀ logThree]
    exact hc
  unfold timeRate
  linarith only [hr,hl]
def bigJ (B J:ℕ) (A δ:ℝ) :=
  (2*timeRate B A+(2*B+1))*log 2≤δ*J-δ
lemma zjA (B:ℕ) (A:ℝ) {δ:ℝ} (hδ:0<δ) :
    ∃ J:ℕ,0< J∧ bigJ B J A δ:=by
  obtain ⟨J,hj,h⟩:=((Filter.eventually_gt_atTop 0).and (zaT
    ((2*timeRate B A+(2*B+1))*log 2+δ) hδ)).exists
  exact ⟨J,hj,by unfold bigJ; linarith only [h]⟩
lemma zqI {B J L:ℕ} {A δ:ℝ} {s:Rows}
    (hj:0< J) (hb:bigJ B J A δ)
    (hs:Good B s) (hl:s.length=2*J*L)
    (hc:full (rowsR s)≤ A*s.length) :
    ∃ a p t:Rows,s= a++p++t∧ p.length= L∧ J*L≤ t.length ∧
      (tower B p:ℝ)*log 2≤δ*J*L-δ*L:=by
  have he:s.length= J*L+J*L:=by rw [hl]; ring
  have hm:=zrk hs hc
  rw [hl] at hm
  push_cast at hm
  obtain ⟨a,p,t,hs',hp,ht,hi⟩:=zlg hj s (by omega:J*L≤ s.length)
    (2*timeRate B A*L) (by linarith only [hm])
  refine ⟨a,p,t,hs',hp,by omega,?_⟩
  unfold tower
  rw [hp]
  push_cast
  unfold bigJ at hb
  change ((rowsT p:ℝ)+_)*log 2≤_
  linarith only [mul_le_mul_of_nonneg_right ht logTwo.le,
    mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg L)]
end za.zd
end
noncomputable section
namespace za.zd
open zc Real Finset
variable {B J L m:ℕ} {A τ δ α D K η κ d:ℝ} {s:Rows}
def tail (m:ℕ) (s:Rows):=full (rowsR s)-sumR (cut m) s
lemma zhZ (m:ℕ) (s:Rows):0≤ tail m s:=sub_nonneg.mpr (zdk m s)
@[simp] lemma zhY (m:ℕ) (s t:Rows) :
    tail m (s++t)= tail m s+tail m t:=by
  simp only [tail,zeu,zaQ,zH]
  ring
lemma zre (hτ:0≤τ) (δ:ℝ) (s:Rows) :
    sumR zT s+δ*s.length≤ sumR (zi τ δ) s:=by
  rw [zaJ]
  exact add_le_add (le_add_of_nonneg_right (mul_nonneg hτ (zA zP _))) le_rfl
lemma zgN (hτ:0≤τ) (hη:0≤η) (hK:0≤ K) (δ:ℝ) (s:Rows) :
    sumR zT s+δ*s.length-slack (zi τ δ) η K s≤ F s:=by
  linarith only [zre hτ δ s,departure hη hK s (zi τ δ)]
structure Control (J:ℕ) (A δ α D κ d:ℝ):Prop where
  jpos:0< J
  gain:0<δ
  price:0<α
  coeff:0< D
  tail:0<κ
  error:0< d
  ratio:32*κ*J=δ
  pay:2*α*A=κ
  tiny:16*d*(D+1)=κ
lemma Control.zfU (h:Control J A δ α D κ d):d≤κ∧10*D*d≤κ:=by
  constructor <;> linarith only [h.tiny,h.error,mul_pos h.error h.coeff]
lemma Control.znL (h:Control J A δ α D κ d)
    (hL:0< L) (hb:bigJ B J A δ)
    (hτ:0≤τ) (hc:Covers B (zi τ δ) η K) (hη:0≤η) (hK:0≤ K)
    (hr:regime B m (zi τ δ) α D)
    (hfix:1+K+log 2≤ d*(2*J*L))
    (hs:Good B s) (hl:s.length=2*J*L)
    (hu:full (rowsR s)≤ A*s.length) (hw:sumR zl s≤ A*s.length)
    (hsl:slack (zi τ δ) η K s≤ d*s.length)
    (hta:zd.tail m s≤κ*s.length):False:=by
  let Z:=(s.length:ℝ)
  let a:=zi τ δ
  have hz:0< Z:=by unfold Z; rw [hl]; have:=h.jpos; positivity
  have hd:=mul_pos h.error hz
  have hk:=mul_pos h.tail hz
  have hrel:δ*L=16*(κ*Z):=by
    unfold Z
    rw [hl]
    push_cast
    linarith only [congrArg (fun v:ℝ => v*L) h.ratio]
  have hbudget:1+K+log 2≤ d*Z:=by unfold Z; rw [hl]; push_cast; exact hfix
  have hbK:K≤ d*Z:=by linarith only [hbudget,logTwo]
  have hdt:d*Z≤κ*Z:=mul_le_mul_of_nonneg_right h.zfU.1 hz.le
  obtain ⟨u,p,t,he,hp,ht,hgrid⟩:=zqI h.jpos hb hs hl hu
  have hh:Good B (u++(p++t)):=by simpa only [← List.append_assoc,← he]
  obtain ⟨hu',hpt⟩:=zaa.mp hh
  obtain ⟨hp',ht'⟩:=zaa.mp hpt
  have he':u++(p++t)= s:=by rw [← List.append_assoc,← he]
  have hsp:slack a η K (p++t)≤2*(d*Z):=by
    have hu₀:=hc.back hu' (p++t)
    rw [he'] at hu₀
    unfold a
    linarith only [hu₀,hsl,hbK]
  have hsp₁:slack a η K p≤3*(d*Z):=by
    linarith only [hc.front ht' p,hsp,hbK]
  have hsp₂:slack a η K t≤3*(d*Z):=by
    linarith only [hc.back hp' t,hsp,hbK]
  have hlower:δ*J*L-δ*L≤ full (pack t).r:=by
    have ht₀: (J:ℝ)*L≤ t.length:=by exact_mod_cast ht
    have h₁:=mul_le_mul_of_nonneg_left ht₀ h.gain.le
    have h₂:=zgN hτ hη hK δ t
    have h₃:F t≤ full (pack t).r:=zfS _
    unfold a at hsp₂
    linarith only [h₁,h₂,h₃,hsp₂,hdt,hrel,hk,zA zbO t]
  have hprec:=zbm B p (pack t) (hgrid.trans hlower)
  have hsignal:10*(κ*Z)≤ strength B p (pack t):=by
    have hn:=zgN hτ hη hK δ p
    rw [hp] at hn
    change F p-_-_≤_ at hprec
    unfold a at hsp₁
    linarith only [hn,hprec,hbudget,hdt,hrel,hsp₁,hk,hK]
  have htail:full (pack t).r-sumR (cut m) t≤κ*Z:=by
    rw [← he',zhY,zhY] at hta
    change zd.tail m t≤_
    rw [he'] at hta
    linarith only [hta,zhZ m u,zhZ m p]
  have hsmall:α*(t.length+sumR zl t)≤κ*Z:=by
    have hw':sumR zl t≤ A*Z:=by
      rw [← he',zH,zH] at hw
      rw [he'] at hw
      linarith only [hw,zA zP u,zA zP p]
    have hw₁:=mul_le_mul_of_nonneg_left
      (add_le_add (le_trans (zcU t) hw') hw') h.price.le
    linarith only [hw₁,congrArg (fun v:ℝ => v*Z) h.pay]
  have hcost:D*(1+3*(slack a η K (p++t)+K))≤κ*Z:=by
    have hh₁:1+3*(slack a η K (p++t)+K)≤10*d*Z:=by
      linarith only [hsp,hbK,hbudget,hK,logTwo]
    linarith only [mul_le_mul_of_nonneg_left hh₁ h.coeff.le,
      mul_le_mul_of_nonneg_right h.zfU.2 hz.le]
  have hsum:=hc.zfV hη hK hr h.coeff.le hp' ht'
  unfold a at hcost
  linarith only [hsum,hcost,hsmall,htail,hsignal,hk]
end za.zd
end
noncomputable section
namespace za.zd
open zc Real
variable {B m M J L Z:ℕ} {A τ δ α D K η κ d:ℝ} {s:Rows}
def deltaCut (m M:ℕ) (s:Rows):=sumR (cut M) s-sumR (cut m) s
@[simp] lemma zkr (m M:ℕ) (s t:Rows) :
    deltaCut m M (s++t)= deltaCut m M s+deltaCut m M t:=by
  simp only [deltaCut,zH]
  ring
def expense (m M:ℕ) (A κ d:ℝ) (a:Block→ℝ) (η K:ℝ) (s:Rows) :=
  (sumR zl s+sumR (cut M) s)/A+deltaCut m M s/κ+slack a η K s/d
lemma zkX (m M:ℕ) (A κ:ℝ) (a:Block→ℝ) (η K:ℝ)
    (hd:0< d) (s t:Rows) :
    expense m M A κ d a η K s+expense m M A κ d a η K t ≤
      expense m M A κ d a η K (s++t)+K/d:=by
  simp only [expense,zH,zkr,add_div]
  linarith only [div_le_div_of_nonneg_right (zcN a η K s t) hd.le,
    show (slack a η K s+slack a η K t)/d =
      slack a η K s/d+slack a η K t/d from add_div ..,
    show (slack a η K (s++t)+K)/d= slack a η K (s++t)/d+K/d from add_div ..]
lemma zcd (m:ℕ) (s:Rows):0≤ sumR (cut m) s :=
  zA (fun _ => zaE _) s
lemma zkY {a:Block→ℝ} (h:Covers B a η K)
    (hm:m≤ M) (hA:0< A) (hk:0<κ) (hd:0< d) (hs:Good B s) :
    0≤ expense m M A κ d a η K s :=
  add_nonneg (add_nonneg
    (div_nonneg (add_nonneg (zA zP _) (zcd ..)) hA.le)
    (div_nonneg (sub_nonneg.mpr (zfE hm _)) hk.le)) (div_nonneg (h _ hs) hd.le)
lemma Control.expensive (h:Control J A δ α D κ d)
    (hA:0< A) (hL:0< L) (hb:bigJ B J A δ)
    (hτ:0≤τ) (hc:Covers B (zi τ δ) η K) (hη:0≤η) (hK:0≤ K)
    (hr:regime B m (zi τ δ) α D)
    (hfix:1+K+log 2≤ d*(2*J*L))
    (hs:Good B s) (hl:s.length=2*J*L)
    (hm:m≤ M) (hM:A*(2*J*L)< full M) :
    (s.length:ℝ)≤ expense m M A κ d (zi τ δ) η K s:=by
  by_contra! hh
  unfold expense at hh
  have h₁:=div_nonneg (add_nonneg (zA zP s) (zcd M s)) hA.le
  have h₂:0≤ deltaCut m M s/κ :=
    div_nonneg (sub_nonneg.mpr (zfE hm s)) h.tail.le
  have h₃:=div_nonneg (hc s hs) h.error.le
  have h₄:sumR zl s+sumR (cut M) s≤ A*s.length:=by
    rw [mul_comm A,← div_le_iff₀ hA]
    linarith only [hh,h₂,h₃]
  have hw:sumR zl s≤ A*s.length:=by linarith only [h₄,zcd M s]
  have hu:sumR (cut M) s≤ A*s.length:=by linarith only [h₄,zA zP s]
  have he:sumR (cut M) s= full (rowsR s):=by
    refine zkq (hu.trans_lt ?_)
    rw [hl]
    push_cast
    exact hM
  have hsl:slack (zi τ δ) η K s≤ d*s.length:=by
    rw [mul_comm d,← div_le_iff₀ h.error]
    linarith only [hh,h₁,h₂]
  have hta:zd.tail m s≤κ*s.length:=by
    rw [mul_comm κ,← div_le_iff₀ h.tail,zd.tail,← he]
    change deltaCut m M s/κ≤_
    linarith only [hh,h₁,h₃]
  rw [he] at hu
  exact h.znL hL hb hτ hc hη hK hr hfix hs hl hu hw hsl hta
lemma zgu {f:Rows→ℝ}
    (hZ:0< Z)
    (hn:∀ s,Good B s→0≤ f s)
    (hm:∀ s t,f s+f t≤ f (s++t)+(Z:ℝ)/2)
    (he:∀ s,Good B s→ s.length= Z→(Z:ℝ)≤ f s)
    (s:Rows) (hs:Good B s): (s.length:ℝ)/2≤ f s+(Z:ℝ)/2:=by
  by_cases ht:Z≤ s.length
  · have hv:s.take Z ++ s.drop Z= s:=List.take_append_drop Z s
    obtain ⟨hu,hw⟩:=zaa.mp (show Good B (s.take Z ++ s.drop Z) by rwa [hv])
    have hj:=he _ hu (by rw [List.length_take,min_eq_left ht])
    have hi:=zgu hZ hn hm he (s.drop Z) hw
    have hq:=hm (s.take Z) (s.drop Z)
    rw [hv] at hq
    rw [List.length_drop,Nat.cast_sub ht] at hi
    linarith only [hi,hj,hq]
  · linarith only [hn _ hs,
      show (s.length:ℝ)≤ Z from Nat.cast_le.mpr (le_of_not_ge ht)]
termination_by s.length
decreasing_by rw [List.length_drop]; omega
end za.zd
end
noncomputable section
namespace za.zd
open zc Real Filter
def averageCap (B:ℕ) (τ:ℝ):=8*(wRate B τ+cRate B τ)
variable {B m M J L:ℕ} {τ δ α D K η κ d A:ℝ} {s:ℕ→ Rows}
lemma Control.zmD (h:Control J A δ α D κ d) (K:ℝ) :
    ∃ L:ℕ,0< L∧1+K+log 2≤ d*(2*J*L)∧ K/d≤(2*(J:ℝ)*L)/2:=by
  have hd:=h.error
  have hj:=h.jpos
  obtain ⟨L,hL,h₁,h₂⟩:=((eventually_gt_atTop 0).and
    ((zaT (1+K+log 2) (by positivity:0< d*(2*(J:ℝ)))).and
    (zaT (K/d) (by positivity:0<(J:ℝ))))).exists
  exact ⟨L,hL,by rwa [mul_assoc] at h₁,by linarith only [h₂]⟩
lemma zjE (m:ℕ) (C:ℝ) :
    ∃ M≥ m,C< full M:=by
  obtain ⟨M,hm,hM⟩:=((eventually_ge_atTop m).and (zaT (C+1) logThree)).exists
  exact ⟨M,hm,by unfold full; linarith only [hM]⟩
lemma Control.zrq (h:Control J A δ α D κ d)
    (hA:0< A) (hL:0< L) (hb:bigJ B J A δ)
    (hτ:0≤τ) (hc:Covers B (zi τ δ) η K) (hη:0≤η) (hK:0≤ K)
    (hr:regime B m (zi τ δ) α D)
    (hfix:1+K+log 2≤ d*(2*J*L)) (hK':K/d≤(2*(J:ℝ)*L)/2)
    (hm:m≤ M) (hM:A*(2*J*L)< full M) (s:Rows) (hs:Good B s) :
    (s.length:ℝ)/2≤ expense m M A κ d (zi τ δ) η K s+(2*(J:ℝ)*L)/2:=by
  have hj:=h.jpos
  have hz:0<2*J*L:=by positivity
  have ht:=zgu (B:=B) (f:=expense m M A κ d (zi τ δ) η K) hz
    (fun _ => zkY hc hm hA h.tail h.error)
    (fun x y => (zkX _ _ _ _ _ _ _ h.error x y).trans
      (add_le_add le_rfl (by push_cast; exact hK')))
    (fun x hx he => he ▸ h.expensive hA hL hb hτ hc hη hK hr hfix hx he hm hM) s hs
  push_cast at ht
  exact ht
lemma LimitCase.average (h:LimitCase B τ δ s) (M:ℕ) :
    ∀ᶠ n in atTop,(sumR zl (s n)+sumR (cut M) (s n))/averageCap B τ≤(n:ℝ)/8:=by
  have hw:=zcT B h.tax
  have hu:=zdc B h.tax
  filter_upwards [h.zin,h.zii M] with n hn ht
  unfold averageCap
  rw [div_le_iff₀ (by positivity)]
  linarith only [hn,ht]
lemma LimitCase.zqC (h:LimitCase B τ δ s) (hd:0< d) (K:ℝ) :
    ∀ᶠ n in atTop,slack (zi τ δ) (d/16) K (s n)/d≤(n:ℝ)/8:=by
  filter_upwards [zaT (1+K) (by positivity:0< d/16)] with n hn
  rw [div_le_iff₀ hd]
  linarith only [h.global (d/16) K n,hn]
lemma LimitCase.zry (h:LimitCase B τ δ s)
    (hc:Control J (averageCap B τ) δ α D κ d)
    (hb:bigJ B J (averageCap B τ) δ)
    (hr:regime B m (zi τ δ) α D) :
    ∃ M≥ m,∀ᶠ n in atTop,κ/8*n≤ deltaCut m M (s n):=by
  have hd:=hc.error
  have hη:0< d/16:=by positivity
  have hA:0< averageCap B τ:=by
    unfold averageCap
    have:=zcT B h.tax
    have:=zdc B h.tax
    positivity
  obtain ⟨K,hK,hk⟩:=h.pace.covers hη
  obtain ⟨L,hL,h₁,h₂⟩:=hc.zmD K
  obtain ⟨M,hm,hM⟩:=zjE m (averageCap B τ*(2*J*L))
  refine ⟨M,hm,?_⟩
  filter_upwards [h.average M,h.zqC hd K,
    zaT (2*(J:ℝ)*L/2) (by norm_num: (0:ℝ)<1/8)] with n hw hs hz
  have he:=hc.zrq hA hL hb h.tax.le hk hη.le hK hr h₁ h₂ hm hM (s n) (h.good n)
  rw [h.length,expense] at he
  have hu: (n:ℝ)/8≤ deltaCut m M (s n)/κ:=by linarith only [hw,hs,hz,he]
  linarith only [(le_div_iff₀ hc.tail).mp hu]
end za.zd
end
noncomputable section
namespace za.zd
open Real Filter
variable {B:ℕ} {τ δ:ℝ} {s:ℕ→ Rows}
lemma LimitCase.increments (h:LimitCase B τ δ s) :
    ∃ c:ℝ,0< c∧∀ m:ℕ,∃ M≥ m,∀ᶠ n in atTop,c*n≤ deltaCut m M (s n):=by
  let A:=averageCap B τ
  have hA:0< A:=by
    unfold A averageCap
    have:=zcT B h.tax
    have:=zdc B h.tax
    positivity
  obtain ⟨J,hj,hb⟩:=zjA B A h.gain
  let κ:=δ/(32*J)
  let α:=κ/(2*A)
  have hd:=h.gain
  have hk:0<κ:=by unfold κ; positivity
  have ha:0<α:=by unfold α; positivity
  refine ⟨κ/8,by positivity,?_⟩
  intro m
  obtain ⟨D,hD,hr⟩:=zij h.tax.le hd ha h.pace m
  let d:=κ/(16*(D+1))
  have hc:Control J A δ α D κ d:=by
    refine ⟨hj,hd,ha,hD,hk,by unfold d; positivity,?_,?_,?_⟩
    · unfold κ
      field_simp
    · unfold α
      field_simp
    · unfold d
      field_simp
  exact h.zry hc hb hr
lemma unbounded
    {c:ℝ} (hg:∀ m:ℕ,∃ M≥ m,∀ᶠ n in atTop,c*n≤ deltaCut m M (s n))
    (j:ℕ):∃ m:ℕ,∀ᶠ n in atTop,(j:ℝ)*c*n≤ sumR (cut m) (s n):=by
  induction j with
  | zero => exact ⟨0,Eventually.of_forall (fun n => by simpa using zcd 0 (s n))⟩
  | succ j ih =>
    obtain ⟨m,hm⟩:=ih
    obtain ⟨M,_,hM⟩:=hg m
    refine ⟨M,?_⟩
    filter_upwards [hm,hM] with n hn ht
    rw [Nat.cast_succ]
    unfold deltaCut at ht
    linarith only [hn,ht]
lemma znO (h:LimitCase B τ δ s):False:=by
  obtain ⟨c,hc,hg⟩:=h.increments
  obtain ⟨j,hj⟩:=exists_nat_gt (cRate B τ/c)
  obtain ⟨m,hm⟩:=unbounded hg j
  obtain ⟨n,hn,h₁,h₂⟩:=((eventually_gt_atTop 0).and (hm.and (h.zii m))).exists
  have ht:=mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hj)
    (Nat.cast_pos.mpr hn:0<(n:ℝ))
  exact (not_lt_of_ge (h₁.trans h₂)) ht
end za.zd
end
noncomputable section
namespace za.zd
open Real
def Rates (B:ℕ) (τ:ℝ):Set ℝ :=
  {δ | ∃ C:ℝ,0≤ C∧∀ s,Good B s→ F s≤ sumR (zi τ δ) s+C}
variable {B:ℕ} {τ δ ε η:ℝ}
lemma zpk (B:ℕ) (hτ:0≤τ): (Rates B τ).Nonempty:=by
  refine ⟨zaz B,0,le_rfl,?_⟩
  intro s hs
  rw [zaJ,add_zero]
  exact hs.zbb.trans (le_add_of_nonneg_left (add_nonneg
    (zA zbO _) (mul_nonneg hτ (zA zP _))))
lemma zod (hne: (Rates B τ).Nonempty) :
    Pace B (zi τ (sInf (Rates B τ))):=by
  intro η hη
  obtain ⟨x,hx,hu⟩:=exists_lt_of_csInf_lt hne (lt_add_of_pos_right
    (sInf (Rates B τ)) hη)
  obtain ⟨C,hC,h⟩:=hx
  refine ⟨C,hC,?_⟩
  intro s hs
  have ht:=h _ hs
  rw [zaJ] at ht ⊢
  linarith only [ht,mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg s.length)]
lemma zhs (τ δ u:ℝ) (s:Rows) :
    sumR (zi τ (δ-u)) s= sumR (zi τ δ) s-u*s.length:=by
  rw [zaJ,zaJ]
  ring
lemma zqQ {n:ℕ} (hn:0< n) (hτ:0≤τ)
    (hδ:0<δ)
    (hh:∀ s,Good B s→ s.length= n→ F s+1≤ sumR (zi τ δ) s) :
    δ-1/n∈ Rates B τ:=by
  let C:=zaz B*n+1
  have hB:=zdd B
  have hc:0≤ C:=by unfold C; positivity
  suffices hs:∀ s,Good B s→ F s≤ sumR (zi τ (δ-1/n)) s+C from ⟨C,hc,hs⟩
  intro s
  induction s using (measure (List.length (α:=Block))).wf.induction with
  | _ s ih =>
    intro hs
    by_cases h:n≤ s.length
    · let p:=s.take n
      let u:=s.drop n
      have he:p++u= s:=List.take_append_drop ..
      obtain ⟨hp,hu⟩:=zaa.mp (show Good B (p++u) by rwa [he])
      have hp':p.length= n:=by rw [show p= s.take n from rfl,List.length_take,min_eq_left h]
      have hu':u.length< s.length:=by unfold u; rw [List.length_drop]; omega
      have hm:=hh p hp hp'
      have hv:=zhs τ δ (1/n) p
      rw [hp',div_mul_cancel₀ _ (by positivity)] at hv
      have hi:=ih u hu' hu
      have hf:=zeP p u
      rw [← he,zH]
      linarith only [hi,hf,hm,hv]
    · have h₁:=(hs.zbb).trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (le_of_not_ge h)) hB)
      have hm:1/(n:ℝ)*s.length≤1:=by
        rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
        exact Nat.cast_le.mpr (le_of_not_ge h)
      change F s≤_ at h₁
      unfold C
      rw [zhs]
      linarith only [h₁,hm,zA (zia hτ hδ.le) s]
lemma znJ (hb:BddBelow (Rates B τ)) (hτ:0≤τ)
    (hδ:0< sInf (Rates B τ)) (n:ℕ) :
    ∃ s,s.length= n∧ Good B s ∧
      sumR (zi τ (sInf (Rates B τ))) s≤ F s+1:=by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨[],rfl,Good.nil B,by simp⟩
  by_contra! hh
  have hr:=zqQ hn hτ hδ (fun s hs hl => (hh s hl hs).le)
  have hle:=csInf_le hb hr
  exact (not_lt_of_ge hle) (sub_lt_self _ (by positivity))
lemma zpl (B:ℕ) (hτ:0<τ) (hδ:0<δ) :
    ∃ x∈ Rates B τ,x≤δ:=by
  by_contra! hf
  have hb:δ∈ lowerBounds (Rates B τ):=fun _ h => (hf _ h).le
  have hne:=zpk B hτ.le
  have hh:=hδ.trans_le (le_csInf hne hb)
  have hb':BddBelow (Rates B τ):=⟨δ,hb⟩
  choose s hl hg hm using znJ hb' hτ.le hh
  exact znO ⟨hτ,hh,zod hne,hl,hg,hm⟩
lemma zjP (B:ℕ) (hε:0<ε) :
    ∃ C:ℝ,0≤ C∧∀ s,Good B s →
      energy (pack s)≤ sumR zT s+ε*sumR zl s+C:=by
  obtain ⟨x,⟨C,hC,h⟩,hx⟩:=zpl B (half_pos hε) (half_pos hε)
  refine ⟨C,hC,?_⟩
  intro s hs
  have he:=h s hs
  unfold F at he
  rw [zaJ] at he
  linarith only [he,mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg s.length),
    mul_le_mul_of_nonneg_left (zcU s) hε.le]
end za.zd
end
noncomputable section
namespace za.Raw
open za.zf za.zw za.zd za.Prefix Finset
def code:Word→ℕ
  | [] => 0
  | false::w => code w
  | true::w => 2^w.length+3*code w
lemma zjN (w:Word):code w≤2^(2*w.length):=by
  induction w with
  | nil => simp [code]
  | cons b w ih =>
    rw [List.length_cons,Nat.mul_add,pow_add]
    have hu:2^w.length≤(2:ℕ)^(2*w.length):=pow_le_pow_right₀ (by decide) (by omega)
    cases b <;> simp only [code] <;> omega
lemma zbZ (u v:Word) :
    code (u++v)=2^v.length*code u+3^ones u*code v:=by
  induction u with
  | nil => simp [code,ones]
  | cons b u ih =>
    cases b <;> simp only [List.cons_append,code,ones,ih,List.length_append,pow_add]
    ring
lemma zdf (u:Word) (b:Bool) :
    code (u++[b])=2*code u+3^ones u*bit b:=by
  cases b <;> simp [zbZ,bit,code]
lemma zfm (u:Word) (b:Bool):code (u++[b]) ≡ bit b [MOD 2]:=by
  have h:3^ones u ≡ 1 [MOD 2]:=by simpa using
    (show 3 ≡ 1 [MOD 2] by decide).pow (ones u)
  have he:=(Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 2 (code u))).add
    (h.mul_right (bit b))
  simpa [zdf] using he
lemma zfn {u v:Word} (hl:u.length= v.length) (ho:ones u= ones v)
    (he:code u ≡ code v [MOD 2^u.length]):u= v:=by
  induction u using List.reverseRecOn generalizing v with
  | nil => simpa using hl.symm
  | append_singleton u b ih =>
    cases v using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton v c =>
      simp only [List.length_append,List.length_singleton] at hl he
      have ha:=he.of_dvd (dvd_pow_self 2 (show u.length+1≠0 by omega))
      have hh:=((zfm u b).symm.trans ha).trans (zfm v c)
      have hbc:b= c:=by
        cases b <;> cases c <;> simp [bit,Nat.ModEq] at hh ⊢
      subst c
      rw [zbH,zbH] at ho
      have hu:=Nat.add_right_cancel ho
      rw [zdf,zdf,hu,pow_succ'] at he
      have hc:=Nat.ModEq.mul_left_cancel' (by decide:2≠0)
        (Nat.ModEq.add_right_cancel' _ he)
      rw [ih (by omega:u.length= v.length) hu hc]
def zu (d j:ℕ):=(words d).filter (fun w => ones w= j)
lemma zE {d j:ℕ} {w:Word} :
    w∈ zu d j↔ w.length= d∧ ones w= j:=by
  rw [zu,mem_filter,ziq]
lemma zdH (d j:ℕ): (zu d j).card= d.choose j:=by
  have he: (zu d j).card*unitMass d j= rowMass d j:=by
    rw [← zcJ,zih,← nsmul_eq_mul,← sum_const,zu,sum_filter]
    apply sum_congr rfl
    intro w _
    by_cases h:ones w= j <;> simp [mark,h]
  unfold rowMass at he
  rw [mul_assoc] at he
  change (zu d j).card*unitMass d j=(d.choose j:ℝ)*unitMass d j at he
  have hp:0< unitMass d j:=by unfold unitMass; have:=zy; positivity
  exact_mod_cast mul_right_cancel₀ hp.ne' he
lemma zbC {d j:ℕ} (hj:j≤ d): (zu d j).Nonempty :=
  card_pos.mp (by rw [zdH]; exact Nat.choose_pos hj)
lemma zfl (d j:ℕ):Set.InjOn code ↑(zu d j):=by
  intro u hu v hv he
  obtain ⟨hl,hr⟩:=zE.mp hu
  obtain ⟨hl',hr'⟩:=zE.mp hv
  exact zfn (hl.trans hl'.symm) (hr.trans hr'.symm) (by rw [he])
def letter (d j:ℕ):Block where
  t:=d
  r:=j
  alphabet:=if j≤ d then (zu d j).image code else {0}
  inhabited:=by
    split
    next hj => exact (zbC hj).image _
    next => exact singleton_nonempty _
  distinguish:=by
    split
    next =>
      intro a ha b hb he
      obtain ⟨u,hu,rfl⟩:=mem_image.mp ha
      obtain ⟨v,hv,rfl⟩:=mem_image.mp hb
      obtain ⟨hl,hr⟩:=zE.mp hu
      obtain ⟨hl',hr'⟩:=zE.mp hv
      exact congrArg code (zfn (hl.trans hl'.symm) (hr.trans hr'.symm)
        (by rwa [hl]))
    next => simp
lemma zbT {d j:ℕ} (hj:j≤ d): (letter d j).alphabet=(zu d j).image code :=
  if_pos hj
lemma zmL {d j:ℕ} (hj:j≤ d): (letter d j).alphabet.card= d.choose j:=by
  rw [zbT hj,card_image_of_injOn (zfl d j),zdH]
lemma zdG {d j:ℕ} (hj:j≤ d):size (letter d j)=(d.choose j:ℝ):=by
  rw [size,zmL hj]
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zf za.zw za.zd Finset
def group (d:ℕ):zb→ Finset Word
  | [] => {[]}
  | j::c => (zu d j ×ˢ group d c).image (fun p => p.1++p.2)
variable {d j n:ℕ} {u v w:Word} {c e:zb}
lemma zaM :
    w∈ group d (j::c)↔∃ u∈ zu d j,∃ v∈ group d c,u++v= w:=by
  simp only [group,mem_image,Prod.exists,mem_product]
  grind
lemma zV (h:w∈ group d c) :
    w.length= width d c∧ ones w= c.sum∧ fits d c:=by
  induction c generalizing w with
  | nil =>
    have he:w=[]:=by simpa [group] using h
    simp [he,ones]
  | cons j c ih =>
    obtain ⟨u,hu,v,hv,rfl⟩:=zaM.mp h
    obtain ⟨hu₁,hu₂⟩:=zE.mp hu
    obtain ⟨hv₁,hv₂,hc⟩:=ih hv
    have hj:j≤ d:=hu₂ ▸ (zdR u).trans_eq hu₁
    simp only [List.length_append,zbH,zbr,hu₁,hu₂,hv₁,hv₂,List.sum_cons,
      zat,hj,hc,and_self]
lemma zcl (hc:fits d c): (group d c).Nonempty:=by
  induction c with
  | nil => exact singleton_nonempty _
  | cons j c ih =>
    obtain ⟨hj,hc⟩:=zat.mp hc
    exact ((zbC hj).product (ih hc)).image _
lemma zma (d n:ℕ) (w:Word) (hw:w.length= n*d) :
    ∃ c∈ book d n,w∈ group d c:=by
  induction n generalizing w with
  | zero =>
    have h:w=[]:=by simpa using hw
    exact ⟨[],by simp [book],by simp [group,h]⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hw
    obtain ⟨c,hc,h⟩:=ih (w.drop d) (by rw [List.length_drop,hw];omega)
    have ht: (w.take d).length= d:=by rw [List.length_take,hw,min_eq_left (by omega)]
    have hj:=(zdR (w.take d)).trans_eq ht
    exact ⟨ones (w.take d)::c,
      zB.mpr ⟨by rw [List.length_cons,(zB.mp hc).1],
        zat.mpr ⟨hj,zay hc⟩⟩,
      zaM.mpr ⟨_,zE.mpr ⟨ht,rfl⟩,_,h,List.take_append_drop ..⟩⟩
lemma zlZ (h:w∈ group d c) (g:w∈ group d e)
    (hl:c.length= e.length):c= e:=by
  induction c generalizing w e with
  | nil => simpa using hl.symm
  | cons j c ih =>
    cases e with
    | nil => simp at hl
    | cons k e =>
      obtain ⟨a,ha,b,hb,rfl⟩:=zaM.mp h
      obtain ⟨u,hu,v,hv,he⟩:=zaM.mp g
      obtain ⟨rfl,rfl⟩:=List.append_inj he
        ((zE.mp hu).1.trans (zE.mp ha).1.symm)
      rw [ih hb hv (Nat.succ.inj hl)]
      exact congrArg (fun l => l::e) ((zE.mp ha).2.symm.trans (zE.mp hu).2)
lemma zbz (h:w∈ group d c) (n:ℕ) :
    w.take (n*d)∈ group d (c.take n):=by
  induction c generalizing w n with
  | nil =>
    have he:w=[]:=by simpa [group] using h
    simp [he,group]
  | cons j c ih =>
    cases n with
    | zero => simp [group]
    | succ n =>
      obtain ⟨u,hu,v,hv,rfl⟩:=zaM.mp h
      have ht:=(zE.mp hu).1
      rw [List.take_succ_cons,Nat.succ_mul,add_comm,List.take_append,
        List.take_of_length_le (show u.length≤ d+n*d by omega),ht,Nat.add_sub_cancel_left]
      exact zaM.mpr ⟨_,hu,_,ih hv n,rfl⟩
lemma zgv (hu:u∈ group d c) (hv:v∈ group d c) (N:ℕ) :
    zaf d N u v:=by
  intro i _ hi
  obtain ⟨n,rfl⟩:=hi
  rw [Nat.mul_comm d n,(zV (zbz hu n)).2.1,
    (zV (zbz hv n)).2.1]
lemma zgt (d j:ℕ) (c:zb) :
    Set.InjOn (fun p:Word × Word => p.1++p.2) ↑(zu d j ×ˢ group d c):=by
  rintro ⟨a,b⟩ ha ⟨u,v⟩ hu he
  obtain ⟨h₁,h₂⟩:=List.append_inj he
    ((zE.mp (mem_product.mp ha).1).1.trans
      (zE.mp (mem_product.mp hu).1).1.symm)
  exact Prod.ext h₁ h₂
lemma zlY {α:Type*} [AddCommMonoid α] (d j:ℕ) (c:zb) (f:Word→α) :
    ∑ w∈ group d (j::c),f w = ∑ u∈ zu d j,∑ v∈ group d c,f (u++v):=by
  rw [group,sum_image (zgt ..),sum_product]
lemma zdw (d j:ℕ) (c:zb) :
    (group d (j::c)).card= d.choose j*(group d c).card:=by
  rw [group,card_image_of_injOn (zgt ..),card_product,zdH]
lemma zdW (d:ℕ) (c:zb) :
    pay d c=(group d c).card*unitMass (width d c) c.sum:=by
  induction c with
  | nil => simp [group,unitMass]
  | cons j c ih =>
    rw [zdV,ih,zdw,Nat.cast_mul,zbr,List.sum_cons,rowMass]
    unfold unitMass
    rw [pow_add,pow_add]
    ring
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zf za.zw Finset
lemma zlU (d n:ℕ):words (n*d)=(book d n).biUnion (group d):=by
  ext w
  rw [ziq,mem_biUnion]
  constructor
  · exact zma d n w
  · rintro ⟨c,hc,hw⟩
    exact (zV hw).1.trans (zX hc)
lemma zlV (d n:ℕ): (↑(book d n):Set zb).PairwiseDisjoint (group d):=by
  rw [pairwiseDisjoint_iff]
  intro a ha c hc hg
  obtain ⟨w,hw⟩:=hg
  exact zlZ (mem_inter.mp hw).1 (mem_inter.mp hw).2
    ((zB.mp ha).1.trans (zB.mp hc).1.symm)
lemma zgr (d n:ℕ) (f:Word→ℝ) :
    trial (n*d) f =
      ∑ c∈ book d n,unitMass (n*d) c.sum * ∑ w∈ group d c,f w:=by
  rw [zih,zlU,sum_biUnion (zlV ..)]
  apply sum_congr rfl
  intro c _
  rw [mul_sum]
  exact sum_congr rfl (fun w hw => by rw [(zV hw).2.1])
lemma zim (d n:ℕ) (f:Word→ℝ) (g:zb→ℝ)
    (hf:∀ c∈ book d n,∀ w∈ group d c,f w= g c) :
    trial (n*d) f = ∑ c∈ book d n,pay d c*g c:=by
  rw [zgr]
  refine sum_congr rfl ?_
  intro c hc
  rw [sum_congr rfl (fun w hw => hf c hc w hw),sum_const,nsmul_eq_mul,
    zdW,zX hc]
  ring
lemma zhc (d n r:ℕ) :
    (∑ c∈ book d n with c.sum= r,pay d c)= rowMass (n*d) r:=by
  have he:=zim d n (fun w => mark (ones w= r)) (fun c => mark (c.sum= r))
    (fun _ _ _ hw => by rw [(zV hw).2.1])
  rw [sum_filter,← zcJ,he]
  exact sum_congr rfl fun c _ => by by_cases h:c.sum= r <;> simp [mark,h]
lemma zol {d n r:ℕ} (S:Finset zb)
    (hs:∀ c∈ S,c∈ book d n∧ c.sum= r) :
    (∑ c∈ S,pay d c)≤ rowMass (n*d) r:=by
  rw [← zhc]
  exact sum_le_sum_of_subset_of_nonneg (fun c hc => mem_filter.mpr (hs c hc))
    (fun _ _ _ => zp ..)
lemma zjo (d n:ℕ) (g:ℕ→ℝ) :
    (∑ c∈ book d n,pay d c*g c.sum) =
      ∑ j∈ range (n*d+1),rowMass (n*d) j*g j:=by
  have hk (c:zb) (hc:c∈ book d n):c.sum∈ range (n*d+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((zay hc).bound.trans_eq (zX hc)))
  rw [← sum_fiberwise_of_maps_to hk]
  refine sum_congr rfl ?_
  intro j _
  rw [← zhc,sum_mul]
  exact sum_congr rfl fun c hc => by rw [(mem_filter.mp hc).2]
lemma zhx (d:ℕ) (r:ℝ) :
    (∑ j∈ range (d+1),rowMass d j*r^j)=(ordQ+ordP*r)^d:=by
  rw [add_comm ordQ,add_pow]
  refine sum_congr rfl ?_
  intro j hj
  have h:=(mem_range.mp hj)
  unfold rowMass
  rw [show ordQ^d= ordQ^j*ordQ^(d-j) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
  rw [ordP,mul_pow,mul_pow]
  ring
lemma zdY (d n:ℕ) (r:ℝ) :
    (∑ c∈ book d n,pay d c*r^c.sum)=(ordQ+ordP*r)^(n*d) :=
  (zjo d n (fun k => r^k)).trans (zhx _ r)
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zf za.zw za.zd za.Prefix Finset
variable {m d j:ℕ} {c:zb}
lemma invert (t m:ℕ) :
    (2:Ring3 m)^t*((2:Ring3 m)^t)⁻¹=1:=by
  have h:Nat.Coprime (2^t) (3^m):=Nat.Coprime.pow _ _ (by decide)
  simpa using ZMod.coe_mul_inv_eq_one (2^t) h
lemma undo (t m:ℕ) (x:Ring3 m) :
    (2:Ring3 m)^t*(((2:Ring3 m)^t)⁻¹*x)= x:=by rw [← mul_assoc,invert,one_mul]
lemma zav (t:ℕ) {x y:Ring3 m}
    (he: (2:Ring3 m)^t*x=2^t*y):x= y:=by
  have hh:=congrArg (fun z => ((2:Ring3 m)^t)⁻¹*z) he
  have hc: ((2:Ring3 m)^t)⁻¹*2^t=1:=by rw [mul_comm,invert]
  simpa only [← mul_assoc,hc,one_mul] using hh
lemma zC (t r:ℕ) (x:Ring3 m) :
    (2:Ring3 m)^t*advance t r x=3^r*x:=undo t m _
lemma zcX (t r u s:ℕ) (x:Ring3 m) :
    advance (t+u) (r+s) x= advance u s (advance t r x):=by
  apply zav (t+u)
  rw [zC,pow_add,pow_add,mul_assoc ((2:Ring3 m)^t),zC,
    mul_left_comm ((2:Ring3 m)^t),zC]
  ring
@[simp] lemma zrR (x:Ring3 m):advance 0 0 x= x:=by simp [advance]
def post (d:ℕ) (c:zb) (v:Ring3 m):=advance (width d c) c.sum v
@[simp] lemma zeb (d:ℕ) (v:Ring3 m):post d [] v= v:=by simp [post]
@[simp] lemma zY (d:ℕ) (c e:zb) (v:Ring3 m) :
    post d (c++e) v= post d e (post d c v):=by
  simp only [post,zan,List.sum_append,zcX]
lemma zoB (d j:ℕ) (c:zb) (v:Ring3 m) :
    post d (j::c) v= post d c (advance d j v):=by
  simp only [post,zbr,List.sum_cons,zcX]
def rawSum {N:ℕ} (p:Block) (y:ZMod N) :=
  ∑ x∈ p.alphabet,phase (y*(x:ZMod N))
def zaw (p:Block) (v:Ring3 m) :=
  rawSum p (advance p.t 0 v)/(size p:ℂ)
def level (p:Block) (v:Ring3 m) :=‖zaw p v‖
lemma zcq (p:Block) (v:Ring3 m):0≤ level p v:=norm_nonneg _
lemma zbk (p:Block) (v:Ring3 m) :
    level p v = ‖rawSum p (advance p.t 0 v)‖ / size p:=by
  rw [level,zaw,norm_div,Complex.norm_real,Real.norm_of_nonneg (zv _).le]
lemma zgK (p:Block) (v:Ring3 m):level p v≤1:=by
  rw [zbk,div_le_one (zv _)]
  unfold rawSum
  refine (norm_sum_le (s:=p.alphabet) (f:=fun x => phase (advance p.t 0 v*(x:Ring3 m)))).trans ?_
  simp only [zbi,sum_const,nsmul_eq_mul,mul_one,size,le_refl]
lemma zox (p q:Block) (v:Ring3 m) (a b:ℕ) :
    phase (advance (join p q).t 0 v*(zx p q (a,b):Ring3 m)) =
      phase (advance p.t 0 v*(a:Ring3 m))*phase (advance q.t 0 (advance p.t p.r v)*(b:Ring3 m)):=by
  rw [← zaW]
  congr 1
  apply zav (p.t+q.t)
  rw [zaS,← mul_assoc,zC,pow_zero,one_mul]
  simp only [zx,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have h₁: (2:Ring3 m)^p.t*advance p.t 0 v= v:=by rw [zC,pow_zero,one_mul]
  have h₂: (2:Ring3 m)^q.t*advance q.t 0 (advance p.t p.r v) =
      advance p.t p.r v:=by rw [zC,pow_zero,one_mul]
  rw [pow_add]
  linear_combination-((2:Ring3 m)^q.t*(a:Ring3 m))*h₁-((2:Ring3 m)^p.t*(b:Ring3 m))*h₂ -
    (b:Ring3 m)*(zC p.t p.r v)
lemma zqx (p q:Block) (v:Ring3 m) :
    zaw (join p q) v= zaw p v*zaw q (advance p.t p.r v):=by
  rw [zaw,zaw,zaw,rawSum,zbd,zaR,Complex.ofReal_mul]
  simp only [zox,← mul_sum,← sum_mul,rawSum]
  exact div_mul_div_comm _ _ _ _ |>.symm
lemma zgJ (p q:Block) (v:Ring3 m) :
    level (join p q) v= level p v*level q (advance p.t p.r v):=by
  rw [level,zqx,norm_mul]; rfl
@[simp] lemma zmO (v:Ring3 m):level blank v=1:=by
  simp [level,zaw,rawSum,blank,size,zaH]
def ze (d:ℕ):zb→ Ring3 m→ℝ
  | [],_ => 1
  | j::c,v => level (letter d j) v*ze d c (advance d j v)
lemma zga (d:ℕ) (c e:zb) (v:Ring3 m) :
    ze d (c++e) v= ze d c v*ze d e (post d c v):=by
  induction c generalizing v with
  | nil => simp [ze]
  | cons j c ih =>
    rw [List.cons_append,ze,ze,ih,zoB,mul_assoc]
lemma zU (d:ℕ) (c:zb) (v:Ring3 m) :
    0≤ ze d c v∧ ze d c v≤1:=by
  induction c generalizing v with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons j c ih =>
    obtain ⟨hn,he⟩:=ih (advance d j v)
    exact ⟨mul_nonneg (zcq _ _) hn,
      (mul_le_mul_of_nonneg_left he (zcq (letter d j) v)).trans
        (by rw [mul_one]; exact zgK ..)⟩
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zf za.zw za.zd za.Prefix Finset
variable {m d j:ℕ} {c:zb}
lemma zcm (w:Word) :
    (2:Ring3 m)^w.length*output w=(code w:Ring3 m):=by
  induction w with
  | nil => simp [output,code]
  | cons b w ih =>
    have hi: (2:Ring3 m)*2⁻¹=1:=by simpa using invert 1 m
    rw [List.length_cons,pow_succ (2:Ring3 m),mul_assoc,output,← mul_assoc (2:Ring3 m),
      hi,one_mul]
    cases b <;> simp [bit,code] <;> rw [← ih]
    ring
lemma zjw (w:Word) (v:Ring3 m) :
    phase (advance w.length 0 v*(code w:Ring3 m))= phase (v*output w):=by
  congr 1
  apply zav w.length
  rw [← mul_assoc,zC,pow_zero,one_mul,mul_left_comm ((2:Ring3 m)^w.length) v,
    zcm]
lemma zjx (u w:Word) (v:Ring3 m) :
    phase (v*output (u++w)) =
      phase (v*output u)*phase (advance u.length (ones u) v*output w):=by
  rw [← zaW]
  congr 1
  apply zav (u++w).length
  rw [mul_left_comm,zcm,zbZ]
  simp only [List.length_append,pow_add,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  linear_combination-((2:Ring3 m)^w.length*v)*(zcm (m:=m) u) -
    (v*(3:Ring3 m)^ones u)*(zcm (m:=m) w) -
    ((2:Ring3 m)^w.length*output w)*(zC u.length (ones u) v)
lemma zmN (hj:j≤ d) (v:Ring3 m) :
    rawSum (letter d j) (advance d 0 v) = ∑ u∈ zu d j,phase (v*output u):=by
  rw [rawSum,zbT hj,sum_image (zfl ..)]
  apply sum_congr rfl
  intro w hw
  exact (zE.mp hw).1 ▸ zjw w v
lemma zmM (hj:j≤ d) (v:Ring3 m) :
    ‖∑ u∈ zu d j,phase (v*output u)‖ = (d.choose j:ℝ)*level (letter d j) v:=by
  have hp:0<(d.choose j:ℝ):=Nat.cast_pos.mpr (Nat.choose_pos hj)
  rw [zbk,zdG hj]
  change _=_*(‖rawSum (letter d j) (advance d 0 v)‖ / _)
  rw [zmN hj,mul_div_cancel₀ _ hp.ne']
lemma zlW (h:fits d c) (v:Ring3 m) :
    ‖∑ w∈ group d c,phase (v*output w)‖ = (group d c).card*ze d c v:=by
  induction c generalizing v with
  | nil => simp [group,output,ze,zaH]
  | cons j c ih =>
    obtain ⟨hj,hc⟩:=zat.mp h
    let U :=∑ w∈ group d c,phase (advance d j v*output w)
    have he (u:Word) (hu:u∈ zu d j) :
        (∑ w∈ group d c,phase (v*output (u++w)))= phase (v*output u)*U:=by
      obtain ⟨hl,hr⟩:=zE.mp hu
      simp only [zjx,hl,hr,U,mul_sum]
    rw [zlY,sum_congr rfl he,← sum_mul,norm_mul,zmM hj]
    unfold U
    rw [ih hc,zdw,Nat.cast_mul,ze]
    ring
lemma zlX (h:fits d c) (v x:Ring3 m) :
    ‖∑ w∈ group d c,phase (v*(output w-x))‖ = (group d c).card*ze d c v:=by
  simp only [sub_eq_add_neg,mul_add,zaW,← sum_mul,norm_mul,zbi,mul_one,
    zlW h]
lemma zpt (h:fits d c) (v x:Ring3 m) :
    unitMass (width d c) c.sum *
      |∑ w∈ group d c,(phase (v*(output w-x))).re| ≤ pay d c*ze d c v:=by
  rw [← Complex.re_sum]
  have hn:0≤ unitMass (width d c) c.sum:=by unfold unitMass; have:=zy; positivity
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hn).trans ?_
  rw [zlX h,zdW]
  exact le_of_eq (by ring)
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zf za.zw za.zd za.Prefix Finset Real
variable {m N r s:ℕ}
lemma zow [NeZero N] (x:ZMod N) :
    (starRingEnd ℂ) (phase x)= phase (-x):=by
  have ht:phase x≠0:=norm_ne_zero_iff.mp (by rw [zbi]; norm_num)
  apply mul_left_cancel₀ ht
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,zbi,← zaW,add_neg_cancel,
    zaH]
  norm_num
lemma zkW [NeZero N] (p:Block) (z:ZMod N) :
    ((‖rawSum p z‖^2:ℝ):ℂ) =
    ∑ i∈ p.alphabet,∑ j∈ p.alphabet,phase (z*((i:ZMod N)-(j:ZMod N))):=by
  rw [Complex.sq_norm,← Complex.mul_conj,rawSum,map_sum,sum_mul]
  refine sum_congr rfl ?_
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by rw [zow,← zaW,mul_sub,sub_eq_add_neg]
lemma zmR (i j r s:ℕ) :
    ((i:G r s).val ≡ (j:G r s).val [MOD 3^r]) ↔
      (i:Ring3 r)= j:=by
  simp only [ZMod.val_natCast,ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_mul_right_mod]
lemma zqY (p:Block) (s:ℕ) (a:G p.r s) :
    ∑ y∈ fiberAt 0 a,‖rawSum p y‖^2≤(3:ℝ)^p.r*pairs p:=by
  let V:=fiberAt 0 a
  have he: ((∑ y∈ V,‖rawSum p y‖^2:ℝ):ℂ) =
      ∑ i∈ p.alphabet,∑ j∈ p.alphabet,
        ∑ y∈ V,phase (y*((i:G p.r s)-(j:G p.r s))):=by
    rw [Complex.ofReal_sum]
    simp_rw [zkW]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hs:0 ≤ ∑ y∈ V,‖rawSum p y‖^2:=sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.norm_of_nonneg hs,← Complex.norm_real,he,zcA,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  unfold V
  simp only [zfx,zmR]
  split <;> simp [zbi]
lemma zqX (p:Block) {N s:ℕ} [NeZero N] (hN:N=3^p.r*3^s)
    (a:ZMod N) (S:Finset (ZMod N))
    (h:∀ v∈ S,advance 0 p.r v= advance 0 p.r a) :
    ∑ y∈ S,‖rawSum p y‖^2≤(3:ℝ)^p.r*pairs p:=by
  subst N
  exact (sum_le_sum_of_subset_of_nonneg
    (show S ⊆ fiberAt 0 a from fun y hy => mem_filter.mpr ⟨mem_univ _,h y hy⟩)
    (fun _ _ _ => sq_nonneg _)).trans (zqY p s a)
lemma unsplit (t r:ℕ) (v:Ring3 m) :
    advance 0 r (advance t 0 v)= advance t r v:=by
  rw [← zcX,add_zero,zero_add]
lemma zkN (p:Block):exp (energy p)=(3:ℝ)^p.r*pairs p/(size p)^2:=by
  have hc:full p.r= log ((3:ℝ)^p.r):=(log_pow _ _).symm
  have he:2*log (size p)= log (size p^2):=by rw [log_pow]; norm_num
  rw [zdo,hc,he,exp_sub,exp_add,exp_log (by positivity),
    exp_log (zbJ _),exp_log (pow_pos (zv _) 2)]
lemma zlf (p:Block) (hr:p.r≤ m) (u:Ring3 m)
    (S:Finset (Ring3 m)) (h:∀ v∈ S,advance p.t p.r v= u) :
    ∑ v∈ S,level p v^2≤ exp (energy p):=by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · exact (sum_empty).le.trans (exp_pos _).le
  let f:=advance p.t 0 (N:=3^m)
  have hf:Function.Injective f:=by
    intro x y he
    have he':=congrArg (fun v:Ring3 m => 2^p.t*v) he
    simpa only [f,zC,pow_zero,one_mul] using he'
  have hp:∀ v∈ S.image f,advance 0 p.r v= advance 0 p.r (f a):=by
    intro v hv
    obtain ⟨b,hb,rfl⟩:=mem_image.mp hv
    rw [show f= advance p.t 0 (N:=3^m) by rfl,unsplit,unsplit,h b hb,h a ha]
  have hn:3^m=3^p.r*(3:ℕ)^(m-p.r):=by rw [← pow_add,Nat.add_sub_of_le hr]
  have he:=zqX p hn (f a) _ hp
  rw [sum_image hf.injOn] at he
  simp only [zbk,div_pow,zkN]
  simp only [div_eq_mul_inv,← sum_mul]
  exact mul_le_mul_of_nonneg_right he (by positivity)
end za.Raw
end
noncomputable section
namespace zc.Pressure
open Finset
variable {ι:Type*} [Fintype ι]
def zo (z x:ι→ℝ):ℝ :=∑ i,z i*x i
def fractional (x:ι→ℝ):Finset ι :=
  univ.filter (fun i => x i≠0∧ x i≠1)
def InBox (x:ι→ℝ):Prop:=∀ i,0≤ x i∧ x i≤1
variable [DecidableEq ι]
def Selects (z:ι→ℝ) (M T:ℝ) (x:ι→ℝ):Prop :=
  ∃ p:Finset ι→ℝ,(∀ S,0≤ p S)∧(∑ S,p S)=1 ∧
    (∀ i,(∑ S with i∈ S,p S)= x i) ∧
    ∀ S,0< p S → |(∑ i∈ S,z i)-T| ≤ M
def vertex (S:Finset ι) (i:ι):ℝ:=if i∈ S then 1 else 0
variable {z x y f:ι→ℝ} {M T:ℝ}
lemma zhf (A:Finset ι) (h : |(∑ i∈ A,z i)-T| ≤ M) :
    Selects z M T (vertex A):=by
  refine ⟨fun S => if S= A then 1 else 0,?_,?_,?_,?_⟩
  · intro S
    by_cases he:S= A <;> simp [he]
  · simp
  · intro i
    simp [vertex]
  · intro S hS
    by_cases he:S= A
    · exact he.symm ▸ h
    · simp [he] at hS
lemma zgY {α β:ℝ} (hx:Selects z M T x) (hy:Selects z M T y)
    (ha:0≤α) (hb:0≤β) (hab:α+β=1)
    (hm:∀ i,f i=α*x i+β*y i) :
    Selects z M T f:=by
  obtain ⟨p,hp,hp1,hpi,hps⟩:=hx
  obtain ⟨q,hq,hq1,hqi,hqs⟩:=hy
  refine ⟨fun S => α*p S+β*q S,?_,?_,?_,?_⟩
  · exact fun S => add_nonneg (mul_nonneg ha (hp S)) (mul_nonneg hb (hq S))
  · rw [sum_add_distrib,← mul_sum,← mul_sum,hp1,hq1,mul_one,mul_one,hab]
  · intro i
    rw [sum_add_distrib,← mul_sum,← mul_sum,hpi i,hqi i,hm i]
  · intro S hs
    rcases (hp S).eq_or_lt with hp0 | hp0
    · rcases (hq S).eq_or_lt with hq0 | hq0
      · simp [← hp0,← hq0] at hs
      · exact hqs S hq0
    · exact hps S hp0
lemma zpL (hx:InBox x) (hz:∀ i,0≤ z i)
    (hm:0≤ M) (hb:∀ i,z i≤ M) (hc: (fractional x).card≤1) :
    Selects z M (zo z x) x:=by
  let A:=univ.filter (fun i => x i=1)
  let B:=univ.filter (fun i => x i≠0)
  have ha: (∑ i∈ A,z i)≤ zo z x:=by
    unfold A zo
    rw [sum_filter]
    refine sum_le_sum ?_
    intro i _
    split
    · next h => rw [h,mul_one]
    · exact mul_nonneg (hz i) (hx i).1
  have hc':zo z x ≤ ∑ i∈ B,z i:=by
    unfold B zo
    rw [sum_filter]
    refine sum_le_sum ?_
    intro i _
    by_cases hi:x i=0
    · simp [hi]
    · rw [if_pos hi]
      exact mul_le_of_le_one_right (hz i) (hx i).2
  have hg: (∑ i∈ B,z i)-(∑ i∈ A,z i)≤ M:=by
    calc
      _ = ∑ i∈ fractional x,z i:=by
        unfold A B fractional
        rw [sum_filter,sum_filter,sum_filter,← sum_sub_distrib]
        refine sum_congr rfl ?_
        intro i _
        by_cases h0:x i=0
        · simp [h0]
        · by_cases h1:x i=1 <;> simp [h0,h1]
      _≤(fractional x).card • M :=
        sum_le_card_nsmul _ _ _ (fun i _ => hb i)
      _≤ M:=by
        rw [nsmul_eq_mul]
        exact mul_le_of_le_one_left hm (by exact_mod_cast hc)
  have ht:∃ t:ℝ,0≤ t∧ t≤1∧∀ i∈ fractional x,x i= t:=by
    by_cases hn: (fractional x).Nonempty
    · obtain ⟨j,hj⟩:=hn
      exact ⟨x j,(hx j).1,(hx j).2,fun i hi =>
        congrArg x (card_le_one.mp hc i hi j hj)⟩
    · exact ⟨0,le_rfl,zero_le_one,fun i hi => (hn ⟨i,hi⟩).elim⟩
  obtain ⟨t,ht0,ht1,he⟩:=ht
  have hA:Selects z M (zo z x) (vertex A):=by
    apply zhf
    rw [abs_le]
    constructor <;> linarith only [ha,hc',hg,hm]
  have hB:Selects z M (zo z x) (vertex B):=by
    apply zhf
    rw [abs_le]
    constructor <;> linarith only [ha,hc',hg,hm]
  refine zgY hA hB (sub_nonneg.mpr ht1) ht0 (by ring) ?_
  intro i
  by_cases h0:x i=0
  · simp [vertex,A,B,h0]
  · by_cases h1:x i=1
    · simp [vertex,A,B,h1]
    · have hi:=he i (mem_filter.mpr ⟨mem_univ _,h0,h1⟩)
      simpa [vertex,A,B,h0,h1] using hi
end zc.Pressure
end
noncomputable section
namespace zc.Pressure
open Finset
def reach (x h:ℝ):ℝ:=if 0< h then (1-x)/h else x/(-h)
lemma zpr {x h:ℝ} (hx:0< x) (hu:x<1) (hh:h≠0) :
    0< reach x h∧(x+reach x h*h=0∨ x+reach x h*h=1):=by
  unfold reach
  split
  · next hp =>
    refine ⟨div_pos (sub_pos.mpr hu) hp,Or.inr ?_⟩
    rw [div_mul_cancel₀ _ hh]
    ring
  · next hn =>
    have hp:=neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hn) hh)
    refine ⟨div_pos hx hp,Or.inl ?_⟩
    rw [div_neg,neg_mul,div_mul_cancel₀ _ hh,add_neg_cancel]
lemma zpq {x h t:ℝ} (hx:0≤ x) (hu:x≤1) (hh:h≠0)
    (ht:0≤ t) (hb:t≤ reach x h):0≤ x+t*h∧ x+t*h≤1:=by
  unfold reach at hb
  split at hb
  · next hp =>
    have h₁:=(le_div_iff₀ hp).mp hb
    exact ⟨add_nonneg hx (mul_nonneg ht hp.le),by linarith only [h₁]⟩
  · next hn =>
    have hp:=neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hn) hh)
    have h₁:=(le_div_iff₀ hp).mp hb
    have h₂:=mul_nonneg ht hp.le
    constructor <;> linarith only [hu,h₁,h₂]
variable {ι:Type*} [Fintype ι] {z x h:ι→ℝ}
def move (x h:ι→ℝ) (t:ℝ) (i:ι):ℝ:=x i+t*h i
lemma zha (x:ι→ℝ) (hz:zo z h=0) (t:ℝ) :
    zo z (move x h t)= zo z x:=by
  calc
    _= zo z x+t*zo z h:=by
      unfold zo move
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by ring)
    _=_:=by rw [hz,mul_zero,add_zero]
lemma zgy (hx:InBox x) (hn:∃ i,h i≠0)
    (hs:∀ i,h i≠0→ i∈ fractional x) :
    ∃ t:ℝ,0< t∧ InBox (move x h t) ∧
      (fractional (move x h t)).card<(fractional x).card:=by
  let S:=univ.filter (fun i => h i≠0)
  have hS:S.Nonempty:=by
    obtain ⟨i,hi⟩:=hn
    exact ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  obtain ⟨k,hk,hmin⟩:=exists_min_image S (fun i => reach (x i) (h i)) hS
  have hk':h k≠0:=(mem_filter.mp hk).2
  obtain ⟨hk₀,hk₁⟩:=(mem_filter.mp (hs k hk')).2
  have hkpos:=lt_of_le_of_ne (hx k).1 (Ne.symm hk₀)
  have hklt:=lt_of_le_of_ne (hx k).2 hk₁
  obtain ⟨ht,hend⟩:=zpr hkpos hklt hk'
  let t:=reach (x k) (h k)
  refine ⟨t,ht,?_,?_⟩
  · intro i
    by_cases hi:h i=0
    · simpa [move,hi] using hx i
    · exact zpq (hx i).1 (hx i).2 hi ht.le (hmin i (mem_filter.mpr ⟨mem_univ i,hi⟩))
  · have sub:fractional (move x h t) ⊆ fractional x:=by
      intro i hi
      by_cases he:h i=0
      · refine mem_filter.mpr ⟨mem_univ _,?_⟩
        simpa [move,he] using (mem_filter.mp hi).2
      · exact hs i he
    refine card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨k,hs k hk',?_⟩)
    intro hmem
    obtain ⟨h₀,h₁⟩:=(mem_filter.mp hmem).2
    exact hend.elim h₀ h₁
lemma ziX [DecidableEq ι] (z:ι→ℝ) (hc:1<(fractional x).card) :
    ∃ h:ι→ℝ,(∃ i,h i≠0)∧(∀ i,h i≠0→ i∈ fractional x) ∧
      zo z h=0:=by
  obtain ⟨i,hi,j,hj,hij⟩:=one_lt_card.mp hc
  by_cases hz:z i=0
  · refine ⟨fun k => if k= i then 1 else 0,⟨i,by simp⟩,?_,?_⟩
    · intro k hk
      by_cases hki:k= i
      · exact hki.symm ▸ hi
      · simp [hki] at hk
    · simp [zo,mul_ite,hz]
  · refine ⟨fun k => (if k= i then z j else 0)-(if k= j then z i else 0),
      ⟨j,by simp [hij.symm,hz]⟩,?_,?_⟩
    · intro k hk
      by_cases hki:k= i
      · exact hki.symm ▸ hi
      by_cases hkj:k= j
      · exact hkj.symm ▸ hj
      · simp [hki,hkj] at hk
    · simp [zo,mul_sub,mul_ite,sum_sub_distrib,mul_comm]
end zc.Pressure
end
noncomputable section
namespace zc.Pressure
open Finset
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
lemma ziJ (z:ι→ℝ) {M:ℝ} (hz:∀ i,0≤ z i)
    (hm:0≤ M) (hb:∀ i,z i≤ M) :
    ∀ x:ι→ℝ,InBox x→ Selects z M (zo z x) x:=by
  intro x
  induction x using (measure (fun v:ι→ℝ => (fractional v).card)).wf.induction with
  | h x ih =>
    intro hx
    rcases le_or_gt (fractional x).card 1 with hc | hc
    · exact zpL hx hz hm hb hc
    obtain ⟨h,hn,hs,hw⟩:=ziX z hc
    obtain ⟨a,ha,hxa,hca⟩:=zgy hx hn hs
    have hn':∃ i,-h i≠0:=by
      obtain ⟨i,hi⟩:=hn
      exact ⟨i,neg_ne_zero.mpr hi⟩
    have hs' (i:ι) (hi : -h i≠0):i∈ fractional x :=
      hs i (neg_ne_zero.mp hi)
    have hw':zo z (fun i => -h i)=0:=by
      unfold zo at hw ⊢
      simp only [mul_neg,sum_neg_distrib,hw,neg_zero]
    obtain ⟨b,hb',hxb,hcb⟩:=zgy (h:=fun i => -h i) hx hn' hs'
    have hA:=ih (move x h a) hca hxa
    have hB:=ih (move x (fun i => -h i) b) hcb hxb
    rw [zha x hw] at hA
    rw [zha x hw'] at hB
    have hp:=add_pos ha hb'
    refine zgY hA hB (div_pos hb' hp).le (div_pos ha hp).le ?_ ?_
    · rw [← add_div,add_comm b a,div_self hp.ne']
    · intro i
      unfold move
      field_simp
      ring
lemma selector (z:ι→ℝ) {M θ:ℝ} (hz:∀ i,0≤ z i)
    (hm:0≤ M) (hb:∀ i,z i≤ M) (hθ:θ∈ Set.Icc (0:ℝ) 1) :
    ∃ p:Finset ι→ℝ,(∀ S,0≤ p S)∧(∑ S,p S)=1 ∧
      (∀ i,(∑ S with i∈ S,p S)=θ) ∧
      ∀ S,0< p S → |(∑ i∈ S,z i)-θ * ∑ i,z i| ≤ M:=by
  have h:=ziJ z hz hm hb (fun _ => θ) (fun _ => hθ)
  have he:zo z (fun _ => θ)=θ * ∑ i,z i:=by
    rw [zo,← sum_mul,mul_comm]
  rw [he] at h
  exact h
lemma zqm [Nonempty ι] (z:ι→ℝ) {θ:ℝ} (hz:∀ i,0≤ z i)
    (hθ:θ∈ Set.Icc (0:ℝ) 1) :
    ∃ p:Finset ι→ℝ,(∀ S,0≤ p S)∧(∑ S,p S)=1 ∧
      (∀ i,(∑ S with i∈ S,p S)=θ) ∧
      ∀ S,0< p S →
        |(∑ i∈ S,z i)-θ * ∑ i,z i| ≤ univ.sup' univ_nonempty z:=by
  obtain ⟨i⟩:=(inferInstance:Nonempty ι)
  have hb (j:ι):z j≤ univ.sup' univ_nonempty z:=le_sup' z (mem_univ j)
  exact selector z hz ((hz i).trans (hb i)) hb hθ
lemma ziZ [Nonempty ι] (z:ι→ℝ) {θ:ℝ} (hz:∀ i,0≤ z i)
    (hθ:θ∈ Set.Icc (0:ℝ) 1) :
    ∃ p:Finset ι→ℝ,(∀ S,0≤ p S)∧(∑ S,p S)=1 ∧
      (∀ i,(∑ S with i∈ S,p S)=θ) ∧
      ∀ S,0< p S →
        θ*(∑ i,z i)-univ.sup' univ_nonempty z ≤ ∑ i∈ S,z i:=by
  obtain ⟨p,hp,h1,hi,hs⟩:=zqm z hz hθ
  refine ⟨p,hp,h1,hi,?_⟩
  intro S hS
  linarith only [(abs_le.mp (hs S hS)).1]
end zc.Pressure
end
noncomputable section
namespace zc.Pressure
open Finset Real
lemma zlh {α:Type*} (S:Finset α) (p x:α→ℝ)
    (hp:∀ i∈ S,0≤ p i) (h1: (∑ i∈ S,p i)=1) :
    exp (∑ i∈ S,p i*x i) ≤ ∑ i∈ S,p i*exp (x i):=by
  let X :=∑ i∈ S,p i*x i
  have hc: (∑ i∈ S,p i*(x i-X+1))=1:=by
    simp only [mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,← sum_mul,h1]
    change X-1*X+1=1
    ring
  calc
    exp X=(∑ i∈ S,p i*(x i-X+1))*exp X:=by rw [hc,one_mul]
    _≤_:=by
      rw [sum_mul]
      refine sum_le_sum ?_
      intro i hi
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hp i hi)
      calc
        _≤ exp (x i-X)*exp X :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (exp_pos _).le
        _= exp (x i):=by rw [← exp_add,sub_add_cancel]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
lemma zqT (p:Finset ι→ℝ) (g:ι→ℝ) {θ:ℝ}
    (hi:∀ i,(∑ S with i∈ S,p S)=θ) :
    (∑ S,p S * ∑ i∈ S,g i) = ∑ i,θ*g i:=by
  have he (S:Finset ι) :
      (∑ i∈ S,g i) = ∑ i,if i∈ S then g i else 0:=by
    rw [sum_ite_mem,univ_inter]
  simp_rw [he,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i _
  rw [← hi i,sum_filter,sum_mul]
  simp only [mul_ite,ite_mul,zero_mul,mul_zero]
lemma zoN (p:Finset ι→ℝ) (hp:∀ S,0≤ p S) (h1: (∑ S,p S)=1)
    {s:ℝ} (hs:0< s) (hi:∀ i,(∑ S with i∈ S,p S)= s/2)
    (f:ι→ℝ) (hf:∀ i,0≤ f i) :
    (∏ i,(f i)^s) ≤ ∑ S,p S * ∏ i∈ S,(f i)^2:=by
  by_cases h0:∃ i,f i=0
  · obtain ⟨i,he⟩:=h0
    have hz: (f i)^s=0:=by rw [he,Real.zero_rpow hs.ne']
    rw [prod_eq_zero (mem_univ i) hz]
    exact sum_nonneg (fun S _ =>
      mul_nonneg (hp S) (prod_nonneg (fun _ _ => sq_nonneg _)))
  have hpos (i:ι):0< f i :=
    lt_of_le_of_ne (hf i) (fun h => h0 ⟨i,h.symm⟩)
  let g (i:ι):=log ((f i)^2)
  have hg (S:Finset ι):exp (∑ i∈ S,g i) = ∏ i∈ S,(f i)^2:=by
    rw [Real.exp_sum]
    exact prod_congr rfl (fun i _ => Real.exp_log (pow_pos (hpos i) 2))
  calc
    _= exp (∑ i,s/2*g i):=by
      rw [Real.exp_sum]
      refine prod_congr rfl ?_
      intro i _
      rw [Real.rpow_def_of_pos (hpos i)]
      congr 1
      unfold g
      rw [Real.log_pow]
      push_cast
      ring
    _= exp (∑ S,p S * ∑ i∈ S,g i):=by rw [zqT p g hi]
    _ ≤ ∑ S,p S*exp (∑ i∈ S,g i) :=
      zlh univ p (fun S => ∑ i∈ S,g i) (fun S _ => hp S) h1
    _=_:=sum_congr rfl (fun S _ => by rw [hg S])
lemma ziY [Nonempty ι] (z:ι→ℝ) (hz:∀ i,0≤ z i)
    {s:ℝ} (hs:0< s) (hu:s≤2) :
    ∃ p:Finset ι→ℝ,(∀ S,0≤ p S)∧(∑ S,p S)=1 ∧
      (∀ i,(∑ S with i∈ S,p S)= s/2) ∧
      (∀ S,0< p S →
        s/2*(∑ i,z i)-univ.sup' univ_nonempty z ≤ ∑ i∈ S,z i) ∧
      ∀ f:ι→ℝ,(∀ i,0≤ f i) →
        (∏ i,(f i)^s) ≤ ∑ S,p S * ∏ i∈ S,(f i)^2:=by
  have hθ:s/2∈ Set.Icc (0:ℝ) 1:=⟨by linarith only [hs],by linarith only [hu]⟩
  obtain ⟨p,hp,h1,hi,hS⟩:=ziZ z hz hθ
  exact ⟨p,hp,h1,hi,hS,zoN p hp h1 hs hi⟩
end zc.Pressure
end
noncomputable section
namespace za.Raw
open za.zf za.zw za.zd za.Prefix Finset Real
open scoped Classical
def pin (p:Block):Block where
  t:=p.t
  r:=p.r
  alphabet:={p.alphabet.min' p.inhabited}
  inhabited:=singleton_nonempty _
  distinguish:=by simp
def keep (P:Prop) (p:Block):=if P then p else pin p
def draw (d:ℕ): (c:zb)→(Fin c.length→ Prop)→ Block
  | [],_ => blank
  | j::c,z => join (keep (z 0) (letter d j)) (draw d c (fun i => z i.succ))
def sizes (d:ℕ): (c:zb)→ Fin c.length→ℝ
  | [],i => Fin.elim0 i
  | j::c,i => Fin.cases (log (size (letter d j))) (sizes d c) i
def mods {m:ℕ} (d:ℕ): (c:zb)→ Ring3 m→ Fin c.length→ℝ
  | [],_,i => Fin.elim0 i
  | j::c,v,i =>
    Fin.cases (level (letter d j) v) (mods d c (advance d j v)) i
variable {m d j:ℕ} {c:zb}
lemma zbB (P:Prop) (p:Block) :
    (keep P p).t= p.t∧(keep P p).r= p.r ∧
      (keep P p).alphabet ⊆ p.alphabet:=by
  unfold keep
  split
  · exact ⟨rfl,rfl,Subset.rfl⟩
  · exact ⟨rfl,rfl,singleton_subset_iff.mpr (min'_mem ..)⟩
lemma zmx (P:Prop) (p:Block) :
    log (size (keep P p))= if P then log (size p) else 0:=by
  by_cases h:P <;> simp [keep,h,pin,size]
lemma zmw (P:Prop) (p:Block) (v:Ring3 m) :
    level (keep P p) v= if P then level p v else 1:=by
  by_cases h:P
  · simp [keep,h]
  simp [keep,h,zbk,rawSum,pin,zbi,size]
lemma zcf (d:ℕ) (c:zb) (z:Fin c.length→ Prop) :
    (draw d c z).t= width d c∧(draw d c z).r= c.sum:=by
  induction c with
  | nil => simp [draw,blank]
  | cons j c ih =>
    obtain ⟨ht,hr,_⟩:=zbB (z 0) (letter d j)
    obtain ⟨hv,hu⟩:=ih (fun i => z i.succ)
    rw [draw,zaS,zai,ht,hr,hv,hu,zbr,List.sum_cons]
    exact ⟨rfl,rfl⟩
lemma zky (hc:fits d c) (z:Fin c.length→ Prop)
    (x:ℕ) (hx:x∈(draw d c z).alphabet) :
    ∃ w∈ group d c,x= code w:=by
  induction c generalizing x with
  | nil =>
    simp [draw,blank] at hx
    exact ⟨[],by simp [group],hx⟩
  | cons j c ih =>
    obtain ⟨hj,hc⟩:=zat.mp hc
    rw [draw,zbA] at hx
    obtain ⟨a,ha,b,hb,rfl⟩:=hx
    have ha':=(zbB (z 0) (letter d j)).2.2 ha
    rw [zbT hj] at ha'
    obtain ⟨u,hu,rfl⟩:=mem_image.mp ha'
    obtain ⟨v,hv,rfl⟩:=ih hc _ _ hb
    refine ⟨u++v,zaM.mpr ⟨_,hu,_,hv,rfl⟩,?_⟩
    rw [zbZ,(zcf ..).1,(zbB ..).2.1,(zV hv).1,(zE.mp hu).2]
    rfl
lemma zkw {B:ℕ} (hc:fits d c) (h:0< width d c) (hu:width d c≤ B)
    (z:Fin c.length→ Prop):Row B (draw d c z):=by
  obtain ⟨ht,hr⟩:=zcf d c z
  refine ⟨ht.symm ▸ h,by rw [ht,hr]; exact hc.bound,Or.inl ⟨ht.trans_le hu,?_⟩⟩
  intro x hx
  obtain ⟨w,hw,rfl⟩:=zky hc z x hx
  exact (zjN w).trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_left _
    ((zV hw).1.trans_le hu)))
lemma zfA (j:ℕ) (c:zb) (f:Fin (j::c).length→ℝ) :
    ∑ i,f i= f 0 + ∑ i:Fin c.length,f i.succ :=
  Fin.sum_univ_succ (n:=c.length) f
lemma zby (j:ℕ) (c:zb) (f:Fin (j::c).length→ℝ) :
    ∏ i,f i= f 0 * ∏ i:Fin c.length,f i.succ :=
  Fin.prod_univ_succ (n:=c.length) f
lemma zkz (d:ℕ) (c:zb) (z:Fin c.length→ Prop) :
    log (size (draw d c z)) = ∑ i,if z i then sizes d c i else 0:=by
  induction c with
  | nil => simp [draw,blank,size]
  | cons j c ih =>
    rw [draw,zaR,log_mul (zv _).ne' (zv _).ne',zmx,ih,
      zfA j c]
    simp [sizes]
lemma zkx (d:ℕ) (c:zb) (z:Fin c.length→ Prop) (v:Ring3 m) :
    level (draw d c z) v = ∏ i,if z i then mods d c v i else 1:=by
  induction c generalizing v with
  | nil => simp [draw]
  | cons j c ih =>
    rw [draw,zgJ,(zbB ..).1,(zbB ..).2.1,zmw,ih,
      zby j c]
    simp [mods]
    rfl
lemma znD (d:ℕ) (c:zb) (v:Ring3 m) :
    ze d c v = ∏ i,mods d c v i:=by
  induction c generalizing v with
  | nil => simp [ze]
  | cons j c ih =>
    rw [ze,ih,zby j c]
    simp [mods]
lemma zqA (hc:fits d c) :
    (∑ i,sizes d c i)= log ((group d c).card:ℝ):=by
  induction c with
  | nil => simp [group]
  | cons j c ih =>
    obtain ⟨hj,hc⟩:=zat.mp hc
    have hp: (0:ℝ)< d.choose j:=Nat.cast_pos.mpr (Nat.choose_pos hj)
    have hq: (0:ℝ)<(group d c).card:=Nat.cast_pos.mpr (card_pos.mpr (zcl hc))
    rw [zfA j c,zdw,Nat.cast_mul,log_mul hp.ne' hq.ne']
    simp [sizes,ih hc,zdG hj]
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zd za.Prefix Finset Real
def rate (ε:ℝ) (s:Rows):=sumR zT s+ε*sumR zl s
@[simp] lemma zpj (ε:ℝ):rate ε []=0:=by simp [rate]
@[simp] lemma zpi (ε:ℝ) (s t:Rows):rate ε (s++t)= rate ε s+rate ε t:=by
  simp only [rate,zH]
  ring
@[simp] lemma zhr (ε:ℝ) (p:Block) :
    rate ε [p]= zT p+ε*zl p:=by simp [rate]
structure Dom (B:ℕ) (ε:ℝ) {m:ℕ} (t r:ℕ) (f:Ring3 m→ℝ) (M:ℝ):Prop where
  nonneg:∀ v,0≤ f v
  charge:0≤ M
  test:∀ (S:Finset (Ring3 m)) (y:Ring3 m→ Ring3 m) (g:Ring3 m→ℝ)
      (K:ℝ),(∀ v,0≤ g v)→0≤ K →
    (∀ s:Rows,Good B s→(pack s).t= t→(pack s).r= r →
      ∑ v∈ S,g v*level (pack s) (y v)^2≤ K*exp (rate ε s)) →
    ∑ v∈ S,g v*f (y v)≤ K*M
variable {m t u r s B:ℕ} {ε M N:ℝ} {f h:Ring3 m→ℝ}
lemma Dom.append (hf:Dom B ε t r f M) (hh:Dom B ε u s h N) :
    Dom B ε (t+u) (r+s) (fun v => f v*h (advance t r v)) (M*N):=by
  refine ⟨fun v => mul_nonneg (hf.nonneg _) (hh.nonneg _),
    mul_nonneg hf.charge hh.charge,?_⟩
  intro S y g K hg hK H
  have Hf:∀ a:Rows,Good B a→(pack a).t= t→(pack a).r= r →
      ∑ v∈ S,(g v*h (advance t r (y v)))*level (pack a) (y v)^2 ≤
        (K*N)*exp (rate ε a):=by
    intro a ha ht hr
    let G:=fun v => g v*level (pack a) (y v)^2
    let Y:=fun v => advance t r (y v)
    have hn (v):0≤ G v:=mul_nonneg (hg v) (sq_nonneg _)
    have Hh:∀ b:Rows,Good B b→(pack b).t= u→(pack b).r= s →
        ∑ v∈ S,G v*level (pack b) (Y v)^2≤ K*exp (rate ε a)*exp (rate ε b):=by
      intro b hb hu hs
      have he:=H (a++b) (zaa.mpr ⟨ha,hb⟩)
        (by rw [zau,zaS,ht,hu]) (by rw [zau,zai,hr,hs])
      simp only [zau,zgJ,ht,hr,mul_pow,zpi,exp_add] at he
      unfold G Y
      simpa only [mul_assoc] using he
    have ht':=hh.test S Y G (K*exp (rate ε a)) hn (by positivity) Hh
    unfold G Y at ht'
    exact le_trans (le_of_eq (sum_congr rfl (fun _ _ => by ring)))
      (ht'.trans_eq (by ring))
  have he:=hf.test S y (fun v => g v*h (advance t r (y v))) (K*N)
    (fun _ => mul_nonneg (hg _) (hh.nonneg _)) (mul_nonneg hK hh.charge) Hf
  exact le_trans (le_of_eq (sum_congr rfl (fun _ _ => by ring))) (he.trans_eq (by ring))
lemma Dom.unit (B m:ℕ) (ε:ℝ):Dom B ε 0 0 (fun _:Ring3 m => 1) 1:=by
  refine ⟨fun _ => zero_le_one,zero_le_one,?_⟩
  intro S y g K _ _ H
  have he:=H [] (Good.nil _) rfl rfl
  simpa only [pack,zpj,zmO,one_pow,exp_zero] using he
lemma Dom.single {p:Block} (hp:Row B p) {C:ℝ} (hc:0≤ C)
    (hn:∀ v,0≤ f v) (hf:∀ v,f v≤ C*level p v^2) :
    Dom B ε p.t p.r f (C*exp (zT p+ε*zl p)):=by
  refine ⟨hn,mul_nonneg hc (exp_pos _).le,?_⟩
  intro S y g K hg _ H
  have he:=H [p] (by simp [Good,hp]) (by simp) (by simp)
  rw [zbI,zhr] at he
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he hc).trans_eq (by ring))
  rw [mul_sum]
  exact sum_le_sum fun v _ => (mul_le_mul_of_nonneg_left (hf _) (hg v)).trans_eq
    (mul_left_comm ..)
lemma Dom.bound (h:Dom B ε t r f M) (hr:r≤ m)
    {C:ℝ} (hc:∀ a,Good B a→ energy (pack a)≤ rate ε a+C)
    {w:Ring3 m} (S:Finset (Ring3 m)) (hs:∀ v∈ S,advance t r v= w) :
    ∑ v∈ S,f v≤ exp C*M:=by
  have hp (a:Rows) (ha:Good B a) (ht: (pack a).t= t) (hu: (pack a).r= r) :
      ∑ v∈ S,(1:ℝ)*level (pack a) (id v)^2≤ exp C*exp (rate ε a):=by
    rw [← exp_add,add_comm]
    simp only [one_mul,id_eq]
    exact (zlf _ (hu.trans_le hr) w S
      (by rw [ht,hu]; exact hs)).trans (exp_le_exp.mpr (hc a ha))
  simpa using h.test S id (fun _ => 1) (exp C) (fun _ => zero_le_one) (exp_pos _).le hp
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zd za.Prefix Finset Real
open scoped Classical
variable {m B d t r:ℕ} {c:zb} {ε a M:ℝ}
lemma Dom.mix {ι:Type*} [Fintype ι] (p:ι→ℝ) (hp:∀ i,0≤ p i)
    (hu: (∑ i,p i)=1) (g:ι→ Ring3 m→ℝ)
    (h:∀ i,0< p i→ Dom B ε t r (g i) M)
    (hM:0≤ M) {f:Ring3 m→ℝ} (hn:∀ v,0≤ f v)
    (hf:∀ v,f v ≤ ∑ i,p i*g i v):Dom B ε t r f M:=by
  refine ⟨hn,hM,?_⟩
  intro V y b K hb hK H
  refine le_trans (sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (hf (y v)) (hb v))) ?_
  simp only [mul_sum]
  rw [sum_comm]
  have ht (i:ι): (∑ v∈ V,b v*(p i*g i (y v)))≤ p i*(K*M):=by
    simp_rw [mul_left_comm (b _) (p i),← mul_sum]
    rcases (hp i).eq_or_lt with h0 | h0
    · rw [← h0,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left ((h i h0).test V y b K hb hK H) h0.le
  simpa only [← sum_mul,hu,one_mul] using sum_le_sum (s:=univ) (fun i _ => ht i)
lemma zgZ (d:ℕ) (c:zb) (v:Ring3 m) :
    ∀ i,0≤ mods d c v i:=by
  induction c generalizing v with
  | nil => exact fun i => Fin.elim0 i
  | cons j c ih =>
    intro i
    apply Fin.cases (n:=c.length) (motive:=fun i => 0≤ mods d (j::c) v i) _ _ i
    · simpa only [mods,Fin.cases_zero] using zcq (letter d j) v
    · intro k
      simpa only [mods,Fin.cases_succ] using ih (advance d j v) k
lemma zhO (hc:fits d c) :
    ∀ i,0≤ sizes d c i∧ sizes d c i≤ d*log 2:=by
  induction c with
  | nil => exact fun i => Fin.elim0 i
  | cons j c ih =>
    obtain ⟨hj,hc⟩:=zat.mp hc
    intro i
    apply Fin.cases (n:=c.length) (motive:=fun i =>
      0≤ sizes d (j::c) i∧ sizes d (j::c) i≤ d*log 2) _ _ i
    · simp only [sizes,Fin.cases_zero,zdG hj]
      have hp:=Nat.choose_pos hj
      have hu:=log_le_log (Nat.cast_pos.mpr hp: (0:ℝ)< d.choose j)
        (by exact_mod_cast Nat.choose_le_two_pow d j: (d.choose j:ℝ)≤2^d)
      rw [log_pow] at hu
      exact ⟨log_nonneg (by exact_mod_cast hp),hu⟩
    · intro k
      simpa only [sizes,Fin.cases_succ] using ih hc k
lemma zoO {ι:Type*} (S:Finset ι) (f:ι→ℝ) (a:ℝ)
    (h:∀ i,0≤ f i): (∏ i∈ S,f i)^a = ∏ i∈ S,(f i)^a:=by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,Real.mul_rpow (h i)
      (prod_nonneg (fun i _ => h i)),ih]
def zbn (d:ℕ) (a:ℝ) (c:zb) :=
  max (full c.sum-a/2*log ((group d c).card:ℝ)+d*log 2) 0
def rowPrice (ε:ℝ) (t:ℕ):=ε*(1+log (1+(t:ℝ)))
lemma extracted (hc:fits d c) (hp:0< width d c) (hu:width d c≤ B)
    (ha:0< a) (ha':a≤2) (ε:ℝ) (m:ℕ) :
    Dom B ε (width d c) c.sum (fun v:Ring3 m => ze d c v^a)
      (exp (zbn d a c+rowPrice ε (width d c))):=by
  have hn:0< c.length:=Nat.pos_of_mul_pos_right (show 0< c.length*d from hp)
  let _:Nonempty (Fin c.length):=⟨⟨0,hn⟩⟩
  obtain ⟨p,hp₀,hp₁,_,hs,hf⟩:=zc.Pressure.ziY
    (sizes d c) (fun i => (zhO hc i).1) ha ha'
  let P (S:Finset (Fin c.length)):=draw d c (fun i => i∈ S)
  refine Dom.mix p hp₀ hp₁ (fun S v => level (P S) v^2) ?_ (exp_pos _).le
    (fun v => rpow_nonneg (zU d c v).1 _) ?_
  · intro S hS
    have hP:=zkw hc hp hu (fun i => i∈ S)
    have ht: (P S).t= width d c:=(zcf ..).1
    have hr: (P S).r= c.sum:=(zcf ..).2
    have he:zT (P S)≤ zbn d a c:=by
      have hl:univ.sup' univ_nonempty (sizes d c)≤ d*log 2 :=
        sup'_le _ _ (fun i _ => (zhO hc i).2)
      have hx:=hs S hS
      rw [zqA hc] at hx
      unfold zT zbn
      rw [hr]
      apply max_le_max _ le_rfl
      have ho:log (size (P S)) = ∑ i∈ S,sizes d c i:=by
        unfold P
        rw [zkz]
        conv_rhs => rw [← univ_inter S,← sum_ite_mem]
        exact sum_congr rfl (fun i _ => by by_cases hi:i∈ S <;> simp [hi])
      linarith only [hl,hx,ho]
    refine ⟨fun _ => sq_nonneg _,(exp_pos _).le,?_⟩
    intro V y g K _ hK H
    have hb:=H [P S] (by simpa only [Good,List.forall_mem_singleton] using hP)
       (by rw [zbI,ht]) (by rw [zbI,hr])
    rw [zbI,zhr,zl,ht] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (add_le_add he le_rfl)) hK)
  · intro v
    rw [znD,zoO _ _ _ (zgZ d c v)]
    refine (hf _ (zgZ d c v)).trans_eq ?_
    refine sum_congr rfl ?_
    intro S _
    unfold P
    rw [zkx,prod_pow]
    have hh: (∏ i∈ S,mods d c v i) = ∏ i,if i∈ S then mods d c v i else 1:=by
      rw [prod_ite_mem,univ_inter]
    rw [hh]
    congr 2
    exact prod_congr rfl (fun i _ => by by_cases hi:i∈ S <;> simp [hi])
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zd za.zw Finset Real
def power:ℝ:=999/1000
def slope:ℝ:=log (4/3)/2000
def pays (H t r:ℕ):Prop:=H≤ t∧13*t≤50*r
instance (H t r:ℕ):Decidable (pays H t r):=by unfold pays; infer_instance
def zad (H t r:ℕ):ℝ:=if pays H t r then (t:ℝ) else 0
lemma zaI:0< power:=by norm_num [power]
lemma zcE:power<1:=by norm_num [power]
lemma zpm:6*log 3≤23*log (4/3):=by
  have hh:=log_le_log (by norm_num: (0:ℝ)<3^29)
    (by norm_num: (3:ℝ)^29≤4^23)
  rw [log_pow,log_pow] at hh
  push_cast at hh
  rw [log_div (by norm_num) (by norm_num)]
  linarith only [hh]
lemma zcC (H t r:ℕ):0≤ zad H t r:=by unfold zad; split <;> simp
variable {d n H t r:ℕ} {c:zb}
def labor (t r:ℕ):ℝ :=-((t:ℝ)+r)*log ordQ
lemma zoM (hc:fits d c):log (pay d c) =
    log ((group d c).card:ℝ)-labor (width d c) c.sum-full c.sum:=by
  have hp:0<((group d c).card:ℝ):=Nat.cast_pos.mpr (card_pos.mpr (zcl hc))
  have:=zy
  rw [zdW,unitMass,log_mul hp.ne' (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,full,labor,
    log_div zy.ne' (by norm_num)]
  ring
lemma discount:4*log 3+19*log ordQ≤0:=by
  have h:=mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ zy.le zbg.2.le 19) (by norm_num: (0:ℝ)≤3^4)
  have:=zy
  have ht:=log_nonpos (by positivity) (h.trans (by norm_num))
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at ht
  norm_num at ht
  exact ht
lemma zkG (h:50*r≤13*t) :
    (1-power/2)*(labor t r+full r)-labor t r ≤ -slope*t:=by
  have ht:=mul_le_mul_of_nonneg_left discount (Nat.cast_nonneg r)
  have he:=mul_le_mul_of_nonpos_right
    (show (50:ℝ)*r≤13*t by exact_mod_cast h) (log_nonpos zy.le zdT)
  have hq:=mul_le_mul_of_nonneg_left
    ((log_le_sub_one_of_pos zy).trans (show ordQ-1≤792/1000-1 by linarith [zbg.2])) (Nat.cast_nonneg t)
  have hh:=mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num: (0:ℝ)<4/3)) (Nat.cast_nonneg t)
  unfold power slope full labor
  linarith only [ht,he,hq,hh,Nat.cast_nonneg (α:=ℝ) t]
lemma zgc (h:r≤ t) :
    (1-power/2)*(labor t r+full r)-labor t r≤ t-slope*t:=by
  have ht:=mul_le_mul_of_nonneg_left zpm (Nat.cast_nonneg r)
  have hr:=mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h) (log_pos (by norm_num: (1:ℝ)<4/3)).le
  have he:=mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num: (0:ℝ)<4/3)) (Nat.cast_nonneg t)
  have hq:0≤ labor t r:=mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr (by positivity)) (log_nonpos zy.le zdT)
  unfold power slope full
  linarith only [ht,hr,he,hq,Nat.cast_nonneg (α:=ℝ) t]
lemma ziK (H:ℕ) (h:r≤ t) :
    (1-power/2)*(labor t r+full r)-labor t r-zad H t r ≤
      H-slope*t:=by
  unfold zad
  split
  · linarith only [zgc h,Nat.cast_nonneg (α:=ℝ) H]
  next hn =>
    unfold pays at hn
    by_cases ht:t< H
    · linarith only [zgc h,show (t:ℝ)≤ H by exact_mod_cast ht.le]
    linarith only [zkG (show 50*r≤13*t by omega),Nat.cast_nonneg (α:=ℝ) H]
def rawPrice (d H:ℕ) (c:zb) :=
  pay d c*exp (zbn d power c-zad H (width d c) c.sum)
lemma zpo (d H:ℕ) (c:zb):0≤ rawPrice d H c :=
  mul_nonneg (zp ..) (exp_pos _).le
lemma zpn (H:ℕ) (hc:fits d c) :
    rawPrice d H c≤ pay d c+exp (d*log 2+H-slope*width d c):=by
  have h₁:=zoM hc
  have h₂:=log_nonpos (zdX hc).le (zom hc)
  have hz:=ziK H hc.bound
  have h₃:0≤1-power/2:=by linarith only [zcE]
  have ho:log ((group d c).card:ℝ)≤ labor (width d c) c.sum+full c.sum:=by
    linarith only [h₁,h₂]
  unfold rawPrice zbn
  rcases le_total (full c.sum-power/2*log ((group d c).card:ℝ)+d*log 2) 0 with h | h
  · rw [max_eq_right h,zero_sub]
    refine le_trans ?_ (le_add_of_nonneg_right (exp_pos _).le)
    exact mul_le_of_le_one_right (zp ..)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (zcC ..)))
  · rw [max_eq_left h]
    refine le_trans ?_ (le_add_of_nonneg_left (zp ..))
    rw [← log_le_iff_le_exp (mul_pos (zdX hc) (exp_pos _)),
      log_mul (zdX hc).ne' (exp_pos _).ne',log_exp]
    linarith only [h₁,hz,mul_le_mul_of_nonneg_left ho h₃]
lemma zpp (hd:log (d+1:ℝ)≤ slope*d) (H n:ℕ) :
    (∑ c∈ book d n,rawPrice d H c)≤1+exp (d*log 2+H):=by
  have he (c:zb) (hc:c∈ book d n) :
      rawPrice d H c≤ pay d c+exp (d*log 2+H-slope*((n:ℝ)*d)):=by
    simpa only [zX hc,Nat.cast_mul] using zpn H (zay hc)
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,zbh,sum_const,nsmul_eq_mul,zjn]
  push_cast
  apply add_le_add le_rfl
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_pow,log_exp]
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)]
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zd Finset Real
open scoped Classical
abbrev Class (m:ℕ):=zb→ Ring3 m→ℝ→ Prop
variable {m d:ℕ} {a b M N:ℝ} {P Q:Class m}
def cost (d:ℕ) (a:ℝ) (c:zb) (v:Ring3 m) (z:ℝ) :=
  pay d c*(ze d c v)^a*exp (-z)
lemma zdi (d:ℕ) (a:ℝ) (c:zb) (v:Ring3 m) (z:ℝ) :
    0≤ cost d a c v z:=mul_nonneg (mul_nonneg (zp ..)
      (rpow_nonneg (zU ..).1 _)) (exp_pos _).le
@[simp] lemma zkj (d:ℕ) (a:ℝ) (v:Ring3 m) (z:ℝ) :
    cost d a [] v z= exp (-z):=by simp [cost,ze]
@[simp] lemma zdj (d:ℕ) (c:zb) (v:Ring3 m) (z:ℝ) :
    cost d 0 c v z= pay d c*exp (-z):=by simp [cost]
lemma zfy (d:ℕ) (a:ℝ) (c e:zb) (v:Ring3 m) (z y:ℝ) :
    cost d a (c++e) v (z+y)= cost d a c v z*cost d a e (post d c v) y:=by
  simp only [cost,zok,zga,mul_rpow (zU ..).1 (zU ..).1,
    neg_add,exp_add]
  ring
lemma zfz (d:ℕ) (a:ℝ) (c:zb) (v:Ring3 m) (z y:ℝ) :
    cost d a c v (z+y)= cost d a c v z*exp (-y):=by
  simp only [cost,neg_add,exp_add,mul_assoc]
lemma zcc (d:ℕ) (c:zb) (v:Ring3 m) {z y:ℝ}
    (hn:0≤ a) (ha:a≤ b) (hz:z≤ y):cost d b c v y≤ cost d a c v z:=by
  have hf:=zU d c v
  have he:ze d c v^b≤ ze d c v^a:=by
    rcases lt_or_eq_of_le ha with hh|hh
    case inr => rw [hh]
    conv_lhs => rw [← sub_add_cancel b a,rpow_add' hf.1 (by linarith)]
    exact mul_le_of_le_one_left (rpow_nonneg hf.1 a) (rpow_le_one hf.1 hf.2 (sub_nonneg.mpr ha))
  exact mul_le_mul (mul_le_mul_of_nonneg_left he (zp ..))
    (exp_le_exp.mpr (neg_le_neg hz)) (exp_pos _).le
    (mul_nonneg (zp ..) (rpow_nonneg hf.1 _))
structure Bound (d:ℕ) (a:ℝ) (P:Class m) (M:ℝ):Prop where
  nonneg:0≤ M
  test:∀ {ι:Type} (S:Finset ι) (c:ι→ zb) (v:ι→ Ring3 m)
    (z:ι→ℝ) (w:Ring3 m),Set.InjOn (fun i => (c i,v i)) ↑S →
      (∀ i∈ S,post d (c i) (v i)= w)→(∀ i∈ S,P (c i) (v i) (z i)) →
      ∑ i∈ S,cost d a (c i) (v i) (z i)≤ M
lemma Bound.weaken (h:Bound d a P M) (hM:M≤ N) :
    Bound d a P N :=
  ⟨h.nonneg.trans hM,fun S c v z w hi hw hp => (h.test S c v z w hi hw hp).trans hM⟩
lemma Bound.zaY (h:Bound d a P M) (ha:0≤ a) (hb:a≤ b) {t:ℝ}
    (he:∀ c v z,Q c v z→∃ y,P c v y∧ y+t≤ z) :
    Bound d b Q (M*exp (-t)):=by
  refine ⟨mul_nonneg h.nonneg (exp_pos _).le,?_⟩
  intro ι S c v z w hi hw hq
  choose! y hy using fun i hh => he _ _ _ (hq i hh)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (h.test S c v y w hi hw (fun i hh => (hy i hh).1)) (exp_pos (-t)).le)
  rw [sum_mul]
  exact sum_le_sum fun i hh => (zcc d _ _ ha hb (hy i hh).2).trans_eq (zfz ..)
lemma Bound.include (h:Bound d a P M) (ha:0≤ a)
    (he:∀ c v z,Q c v z→∃ y,P c v y∧ y≤ z) :
    Bound d a Q M:=by
  simpa using h.zaY ha le_rfl (t:=0) (Q:=Q) (by simpa using he)
def emptyClass (m:ℕ):Class m:=fun c _ z => c = []∧ z=0
lemma Bound.unit (d m:ℕ) (a:ℝ):Bound d a (emptyClass m) 1:=by
  refine ⟨zero_le_one,?_⟩
  intro ι S c v z w hi hw hp
  by_cases hs:S.Nonempty
  · obtain ⟨i,hi'⟩:=hs
    rw [sum_eq_single_of_mem i hi' (by
      intro j hj hn
      exfalso
      apply hn
      apply hi hj hi'
      have h₁:=hw i hi'
      have h₂:=hw j hj
      simp only [(hp i hi').1,(hp j hj).1,zeb] at h₁ h₂ ⊢
      rw [h₁,h₂])]
    simp only [(hp i hi').1,(hp i hi').2,zkj,neg_zero,exp_zero,le_refl]
  · simp [not_nonempty_iff_eq_empty.mp hs]
def cat (d:ℕ) (P Q:Class m):Class m:=fun c v z =>
  ∃ e f y t,c= e++f∧ z= y+t∧ P e v y∧ Q f (post d e v) t
def shift (t:ℝ) (P:Class m):Class m:=fun c v z =>
  ∃ y,P c v y∧ z= y+t
lemma Bound.shifted (h:Bound d a P M) (ha:0≤ a) (t:ℝ) :
    Bound d a (shift t P) (M*exp (-t)) :=
  h.zaY ha le_rfl (fun _ _ _ ⟨y,hy,hz⟩ => ⟨y,hy,hz.ge⟩)
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zd Finset Real
open scoped Classical
lemma zqZ {ι κ:Type} [DecidableEq κ] (S:Finset ι) (g:ι→κ)
    (f h:ι→ℝ) {M N:ℝ} (hm:0≤ M) (hf:∀ i∈ S,0≤ f i)
    (hh:∀ i∈ S,0≤ h i)
    (hmass:∀ k∈ S.image g,∑ i∈ S with g i= k,f i≤ M)
    (hn:∀ u:κ→ι,(∀ k∈ S.image g,u k∈ S∧ g (u k)= k) →
      ∑ k∈ S.image g,h (u k)≤ N) [Nonempty ι] :
    ∑ i∈ S,f i*h i≤ M*N:=by
  have pick (k:κ) (hk:k∈ S.image g) :
      ∃ i∈ S,g i= k∧∀ j∈ S,g j= k→ h j≤ h i:=by
    have he: (S.filter (fun i => g i= k)).Nonempty:=by
      obtain ⟨i,hi,hj⟩:=mem_image.mp hk
      exact ⟨i,mem_filter.mpr ⟨hi,hj⟩⟩
    obtain ⟨i,hi,hj⟩:=exists_max_image _ h he
    exact ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2,
      fun j h₁ h₂ => hj j (mem_filter.mpr ⟨h₁,h₂⟩)⟩
  choose! u hu using pick
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem g hi)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hn u (fun k hk => ⟨(hu k hk).1,(hu k hk).2.1⟩)) hm)
  rw [mul_sum]
  refine sum_le_sum (fun k hk => le_trans ?_
    (mul_le_mul_of_nonneg_right (hmass k hk) (hh _ (hu k hk).1)))
  rw [sum_mul]
  exact sum_le_sum fun j hj =>
    let he:=mem_filter.mp hj
    mul_le_mul_of_nonneg_left ((hu k hk).2.2 j he.1 he.2) (hf j he.1)
variable {m d:ℕ} {a M N:ℝ} {P Q:Class m}
lemma Bound.append (hp:Bound d a P M) (hq:Bound d a Q N) :
    Bound d a (cat d P Q) (M*N):=by
  refine ⟨mul_nonneg hp.nonneg hq.nonneg,?_⟩
  intro ι S c v z w hi hw h
  by_cases hs:S.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]; exact mul_nonneg hp.nonneg hq.nonneg
  have:Nonempty ι:=⟨hs.choose⟩
  choose! e f y t ht using h
  let g:=fun i => (f i,post d (e i) (v i))
  let A:=fun i => cost d a (e i) (v i) (y i)
  let B:=fun i => cost d a (f i) (post d (e i) (v i)) (t i)
  have hl (k:zb × Ring3 m) (_:k∈ S.image g) :
      ∑ i∈ S with g i= k,A i≤ M:=by
    refine hp.test _ e v y k.2 ?_ ?_ ?_
    · intro i h₁ j h₂ he
      obtain ⟨h₃,h₄⟩:=mem_filter.mp h₁
      obtain ⟨h₅,h₆⟩:=mem_filter.mp h₂
      obtain ⟨he₁,he₂⟩:=Prod.mk.inj he
      have he₃:f i= f j:=congrArg Prod.fst (h₄.trans h₆.symm)
      apply hi h₃ h₅
      simp only [(ht i h₃).1,(ht j h₅).1,he₁,he₂,he₃]
    · exact fun i hh => congrArg Prod.snd (mem_filter.mp hh).2
    · exact fun i hh => (ht i (mem_filter.mp hh).1).2.2.1
  have hr (u:zb × Ring3 m→ι)
      (hu:∀ k∈ S.image g,u k∈ S∧ g (u k)= k) :
      ∑ k∈ S.image g,B (u k)≤ N:=by
    refine hq.test _ (fun k => f (u k)) (fun k => post d (e (u k)) (v (u k)))
      (fun k => t (u k)) w ?_ ?_ ?_
    · intro i h₁ j h₂ he
      exact (hu i h₁).2.symm.trans (he.trans (hu j h₂).2)
    · intro k hk
      rw [← zY,← (ht _ (hu k hk).1).1]
      exact hw _ (hu k hk).1
    · exact fun k hk => (ht _ (hu k hk).1).2.2.2
  refine le_trans ?_ (zqZ S g A B hp.nonneg (fun _ _ => zdi ..)
    (fun _ _ => zdi ..) hl hr)
  exact le_of_eq (sum_congr rfl (fun i hh => by
    rw [(ht i hh).1,(ht i hh).2.1,zfy]))
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zd za.zf Finset Real
open scoped Classical
variable {m d:ℕ} {a M N:ℝ} {P Q R:Class m}
lemma Bound.byPieces {κ:Type} {F:κ→ Class m} {h:κ→ℝ}
    (hM:0≤ M) (hb:∀ x,Bound d a (F x) (h x))
    (hs:∀ S:Finset κ,∑ x∈ S,h x≤ M)
    (hsplit:∀ c v z,P c v z→∃ x,F x c v z) :
    Bound d a P M:=by
  refine ⟨hM,?_⟩
  intro ι S c v z w hi hw hp
  by_cases he:S.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp he,sum_empty]; exact hM
  obtain ⟨i,hh⟩:=he
  have:Nonempty κ:=⟨(hsplit _ _ _ (hp i hh)).choose⟩
  choose! u hu using fun j hj => hsplit _ _ _ (hp j hj)
  rw [← sum_fiberwise_of_maps_to (fun j hj => mem_image_of_mem u hj)]
  refine le_trans (sum_le_sum (fun x _ => (hb x).test _ c v z w
    (hi.mono (filter_subset _ _)) (fun j hj => hw j (mem_filter.mp hj).1) ?_)) (hs _)
  intro j hj
  obtain ⟨hj₁,rfl⟩:=mem_filter.mp hj
  exact hu j hj₁
lemma Bound.union (hp:Bound d a P M) (hq:Bound d a Q N)
    (he:∀ c v z,R c v z→ P c v z∨ Q c v z) :
    Bound d a R (M+N):=by
  refine ⟨add_nonneg hp.nonneg hq.nonneg,?_⟩
  intro ι S c v z w hi hw hr
  rw [← sum_filter_add_sum_filter_not S (fun i => P (c i) (v i) (z i))]
  refine add_le_add
    (hp.test _ c v z w (hi.mono (filter_subset _ _))
      (fun i hh => hw i (mem_filter.mp hh).1) (fun i hh => (mem_filter.mp hh).2))
    (hq.test _ c v z w (hi.mono (filter_subset _ _))
      (fun i hh => hw i (mem_filter.mp hh).1) ?_)
  intro i hh
  obtain ⟨h₁,h₂⟩:=mem_filter.mp hh
  exact (he _ _ _ (hr i h₁)).resolve_left h₂
lemma zcB {h:ℕ→ℝ} (hn:∀ n,0≤ h n)
    (hs:∀ n,∑ i∈ range n,h i≤ M) (S:Finset ℕ) :
    ∑ i∈ S,h i≤ M:=by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hn i))
    (hs (S.sup id+1))
  exact fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
def label (n:ℕ):=4*log (1+(n:ℝ))
lemma zdA (S:Finset ℕ) : ∑ n∈ S,exp (-label n)≤2:=by
  simpa [label,token,zc.Cover.logGap] using zcB (fun n => (zrl n).le) zrn S
lemma Bound.labels {F:ℕ→ Class m} (ha:0≤ a)
    (hb:∀ n,Bound d a (F n) M) (hsplit:∀ c v z,P c v z →
      ∃ n y,F n c v y∧ y+label n≤ z) :
    Bound d a P (M*2):=by
  have hm:=(hb 0).nonneg
  let E:Class m:=fun c v z => ∃ n,shift (label n) (F n) c v z
  have he:Bound d a E (M*2):=by
    refine Bound.byPieces (mul_nonneg hm (by norm_num))
      (fun n => (hb n).shifted ha (label n)) ?_ (fun _ _ _ h => h)
    intro S
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (zdA S) hm
  apply he.include ha
  intro c v z h
  obtain ⟨n,y,hp,hz⟩:=hsplit c v z h
  exact ⟨_,⟨n,y,hp,rfl⟩,hz⟩
def times (d:ℕ) (P:Class m):ℕ→ Class m
  | 0 => emptyClass m
  | n+1 => cat d P (times d P n)
def star (d:ℕ) (P:Class m):Class m:=fun c v z => ∃ n,times d P n c v z
lemma Bound.timesBound (h:Bound d a P M) (n:ℕ) :
    Bound d a (times d P n) (M^n):=by
  induction n with
  | zero => rw [times,pow_zero]; exact Bound.unit ..
  | succ n ih => rw [times,pow_succ']; exact h.append ih
lemma Bound.starBound (h:Bound d a P (1/2)) :
    Bound d a (star d P) 2:=by
  apply Bound.byPieces (by norm_num) h.timesBound _ (fun _ _ _ e => e)
  apply zcB (fun i => by positivity)
  intro n
  rw [geom_sum_eq (by norm_num: (1:ℝ)/2≠1),div_le_iff_of_neg (by norm_num)]
  linarith only [show (0:ℝ)≤(1/2)^n by positivity]
lemma zcO (d:ℕ) (P:Class m) (v:Ring3 m):star d P [] v 0:=⟨0,rfl,rfl⟩
lemma zeD {e f:zb} {v:Ring3 m} {x y:ℝ} (he:P e v x)
    (hf:star d P f (post d e v) y):star d P (e++f) v (x+y):=by
  obtain ⟨n,hn⟩:=hf
  exact ⟨n+1,e,f,x,y,rfl,rfl,he,hn⟩
end za.Raw
end
noncomputable section
namespace za.Full
structure Step where
  t:ℕ
  r:ℕ
  c:ℤ
deriving DecidableEq
def zn (b:Step):Prop:=b.t≤8*b.r∧2*b.r≤ b.t
structure Motion (d:ℕ) (x:ℝ) (b:Step) (y:ℝ):Prop where
  wide:d≤ b.t
  hits:b.r≤ b.t
  carry : ¬(2:ℤ)^d∣ b.c
  small : |y| ≤ (2:ℝ)^d
  link: (3:ℝ)^b.r*y=2^b.t*(x+(b.c:ℝ))
inductive Tape (d:ℕ):ℝ→ List Step→ℝ→ Prop where
  | nil (x:ℝ):Tape d x [] x
  | cons {x y z:ℝ} {b:Step} {s:List Step} :
      Motion d x b y→ Tape d y s z→ Tape d x (b::s) z
def elapsed:List Step→ℕ
  | [] => 0
  | b::s => b.t+elapsed s
def landed:List Step→ℕ
  | [] => 0
  | b::s => b.r+landed s
def approx:List Step→ℤ→ℤ
  | [],c => -c
  | b::s,c => 3^b.r*approx s c-2^(b.t+elapsed s)*b.c
variable {d:ℕ} {x y z:ℝ} {s u:List Step} {b:Step}
@[simp] lemma zdn (s u:List Step) :
    elapsed (s ++ u)= elapsed s+elapsed u:=by
  induction s with
  | nil => simp [elapsed]
  | cons b s ih => simp [elapsed,ih,add_assoc]
lemma Tape.cut (h:Tape d x (s ++ u) z):∃ y,Tape d x s y∧ Tape d y u z:=by
  induction s generalizing x with
  | nil => exact ⟨x,.nil _,h⟩
  | cons b s ih =>
    cases h with
    | cons e g =>
      obtain ⟨w,h₁,h₂⟩:=ih g
      exact ⟨w,.cons e h₁,h₂⟩
lemma Tape.zmB (h:Tape d x s y):landed s≤ elapsed s:=by
  induction h with
  | nil => exact le_rfl
  | cons e _ ih => exact Nat.add_le_add e.hits ih
lemma prime23:IsCoprime (2:ℤ) 3:=⟨-1,1,by norm_num⟩
lemma Tape.ziI (h:Tape d x s y) (c:ℤ) (hc : ¬ (2:ℤ)^d∣ c) :
    ¬(2:ℤ)^d∣ approx s c:=by
  induction h with
  | nil => simpa [approx] using hc
  | @cons x y z b s e _ ih =>
    have hm: (2:ℤ)^d∣2^(b.t+elapsed s)*b.c :=
      dvd_mul_of_dvd_left (pow_dvd_pow _ (e.wide.trans (Nat.le_add_right ..))) _
    rw [approx,dvd_sub_left hm]
    exact fun g => ih ((prime23.pow).dvd_of_dvd_mul_left g)
lemma Tape.identity (h:Tape d x s y) (c:ℤ) :
    2^(elapsed s)*x-(approx s c:ℝ)=3^(landed s)*(y+c):=by
  induction h with
  | nil => simp [approx,elapsed,landed]
  | @cons x y z b s e _ ih =>
    simp only [approx,elapsed,landed,pow_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,
      Int.cast_ofNat]
    rw [mul_assoc ((3:ℝ)^b.r),← ih]
    linear_combination-(2:ℝ)^(elapsed s)*e.link
lemma zbo (n:ℕ): (3:ℝ)^n≤2^(2*n):=by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
lemma zpx (h:zn b) :
    (3:ℝ)^b.r*2^(b.t/8)≤2^b.t:=by
  apply le_of_pow_le_pow_left₀ (n:=4) (by positivity) (by norm_num)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm b.r 4,pow_mul]
  have he:=pow_le_pow_left₀ (by norm_num: (0:ℝ)≤3^4)
    (by norm_num: (3:ℝ)^4≤2^7) b.r
  rw [← pow_mul (2:ℝ)] at he
  refine (mul_le_mul_of_nonneg_right he (by positivity:0≤(2:ℝ)^((b.t/8)*4))).trans ?_
  rw [← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have:=h.2
  omega
lemma Motion.zdh (h:Motion d x b y) (hb:zn b) {L:ℕ}
    (ht:8*(L+d)≤ b.t): (2:ℝ)^L * |x+b.c| ≤ 1:=by
  have hs: (3:ℝ)^b.r*2^(L+d)≤2^b.t:=by
    refine le_trans ?_ (zpx hb)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity: (0:ℝ)<2^b.t)
  have he:=congrArg abs h.link
  simp only [abs_mul,abs_of_pos (by positivity:0<(3:ℝ)^b.r),
    abs_of_pos (by positivity:0<(2:ℝ)^b.t)] at he
  rw [mul_left_comm,← he,mul_one,mul_left_comm]
  rw [pow_add] at hs
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.small
    (by positivity:0≤(2:ℝ)^L)) (by positivity:0≤(3:ℝ)^b.r)).trans hs
lemma Tape.accuracy (h:Tape d x s y) (e:Motion d y b z) (hb:zn b)
    {L:ℕ} (ht:8*(L+2*elapsed s+d)≤ b.t) :
    2^L * |2^(elapsed s)*x-(approx s b.c:ℝ)| ≤ (1:ℝ):=by
  rw [h.identity,abs_mul,abs_of_pos (by positivity:0<(3:ℝ)^(landed s)),← mul_assoc]
  refine le_trans ?_ (e.zdh hb ht)
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left ((zbo _).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ h.zmB))) (by positivity)
lemma ziH (s u:List Step) (b:Step) (c:ℤ) :
    (3:ℤ)^b.r∣ approx (s ++ b::u) c-2^(elapsed (b::u))*approx s b.c:=by
  induction s with
  | nil =>
    simp only [List.nil_append,approx,elapsed]
    rw [mul_neg,sub_neg_eq_add,sub_add_cancel]
    exact dvd_mul_right _ _
  | cons a s ih =>
    have he:approx ((a::s) ++ b::u) c-2^(elapsed (b::u))*approx (a::s) b.c =
        3^a.r*(approx (s ++ b::u) c-2^(elapsed (b::u))*approx s b.c):=by
      simp only [List.cons_append,approx,zdn,pow_add]
      ring
    rw [he]
    exact dvd_mul_of_dvd_right ih _
end za.Full
end
noncomputable section
namespace za.Full
def Sees (d:ℕ) (x:ℝ) (s:List Step) (b:Step):Prop :=
  zn b∧∃ y z,Tape d x s y∧ Motion d y b z
structure NearSight (d L:ℕ) (x:ℝ) (s:List Step) (b:Step):Prop where
  sees:Sees d x s b
  width:elapsed s+d+2≤ L
  zbm:8*(2+2*elapsed s+d)≤ b.t
structure FarSight (d W:ℕ) (x:ℝ) (s:List Step) (b:Step):Prop where
  sees:Sees d x s b
  width:elapsed s≤ W
  zbm:8*(8*W+2*elapsed s+d)≤ b.t
def Ordered (s:List Step) (b:Step) (u:List Step) (a:Step):Prop :=
  (s= u∧ b= a)∨∃ v,u= s ++ b :: v
structure Clue (L W:ℕ) (x:ℝ) (n:ℕ) (A:ℤ):Prop where
  span:n≤ W
  size: (1:ℝ)≤2^L * |x|
  error:2^(8*W) * |2^n*x-(A:ℝ)| ≤ (1:ℝ)
  order : ¬(3:ℤ)^L∣ A
variable {d L W:ℕ} {x y z:ℝ} {s u:List Step} {a b:Step}
lemma NearSight.approx (h:NearSight d L x s b) :
    1 ≤ |(Full.approx s b.c:ℝ)| ∧
    4 * |2^(elapsed s)*x-(Full.approx s b.c:ℝ)| ≤ (1:ℝ):=by
  obtain ⟨hb,_,_,hs,he⟩:=h.sees
  have hn:Full.approx s b.c≠0 :=
    fun h₀ => hs.ziI _ he.carry (h₀.symm ▸ dvd_zero _)
  refine ⟨by exact_mod_cast Int.one_le_abs hn,?_⟩
  simpa only [show (2:ℝ)^2=4 by norm_num] using hs.accuracy he hb h.zbm
lemma NearSight.size (h:NearSight d L x s b):1≤2^L * |x| :=by
  have he:=abs_sub_abs_le_abs_sub (Full.approx s b.c:ℝ) (2^(elapsed s)*x)
  rw [abs_sub_comm,abs_mul,abs_of_pos (by positivity: (0:ℝ)<2^(elapsed s))] at he
  have hi:elapsed s+1≤ L:=by have:=h.width; omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num: (1:ℝ)≤2) hi) (abs_nonneg x))
  rw [pow_succ]
  linarith only [h.approx.1,h.approx.2,he]
lemma NearSight.znS (h:NearSight d L x s b) (hx : |x| ≤ (2:ℝ)^d) :
    ¬ (3:ℤ)^(elapsed s+d+2)∣ Full.approx s b.c:=by
  have he:=abs_sub_abs_le_abs_sub (Full.approx s b.c:ℝ) (2^(elapsed s)*x)
  rw [abs_sub_comm,abs_mul,abs_of_pos (by positivity: (0:ℝ)<2^(elapsed s))] at he
  have hq:=mul_le_mul_of_nonneg_left hx (by positivity: (0:ℝ)≤2^(elapsed s))
  rw [← pow_add] at hq
  have hu : |(Full.approx s b.c:ℝ)| < (3:ℝ)^(elapsed s+d+2):=by
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by norm_num: (0:ℝ)≤2)
      (by norm_num: (2:ℝ)≤3) (elapsed s+d+2))
    rw [pow_add]
    linarith only [hq,he,h.approx.2,one_le_pow₀ (show (1:ℝ)≤2 by norm_num)
      (n:=elapsed s+d)]
  intro hdiv
  have hv : |Full.approx s b.c| < (3:ℤ)^(elapsed s+d+2):=by exact_mod_cast hu
  have hi:=Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by
    exact_mod_cast (show (Int.natAbs (Full.approx s b.c):ℤ) <
      (Int.natAbs ((3:ℤ)^(elapsed s+d+2)):ℤ) from by
        rw [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos
          (by positivity: (0:ℤ)<3^(elapsed s+d+2))]; exact hv))
  have:=h.approx.1
  norm_num [hi] at this
lemma NearSight.zlc (h:NearSight d L x s b) (hx : |x| ≤ (2:ℝ)^d)
    (ho:Ordered s b u a) : ¬ (3:ℤ)^L∣ Full.approx u a.c:=by
  intro hd
  have hm:=dvd_trans (pow_dvd_pow (3:ℤ) h.width) hd
  apply h.znS hx
  rcases ho with ⟨rfl,rfl⟩ | ⟨v,rfl⟩
  · exact hm
  · have ht:elapsed s+d+2≤ b.r:=by
      have:=h.zbm
      have:=h.sees.1.1
      omega
    have hg:=dvd_trans (pow_dvd_pow (3:ℤ) ht) (ziH s v b a.c)
    exact (prime23.symm.pow).dvd_of_dvd_mul_left ((dvd_sub_right hm).mp hg)
lemma znh (h:NearSight d L x s b) (g:FarSight d W x u a)
    (hx : |x| ≤ (2:ℝ)^d) (ho:Ordered s b u a) :
    Clue L W x (elapsed u) (approx u a.c):=by
  obtain ⟨ha,_,_,hu,he⟩:=g.sees
  exact ⟨g.width,h.size,hu.accuracy he ha g.zbm,h.zlc hx ho⟩
lemma Motion.zju (h:Motion d x a y) (g:Motion d x b z)
    (ha:zn a) (hb:zn b) (ta:8*(2+d)≤ a.t) (tb:8*(2+d)≤ b.t) :
    a.c= b.c:=by
  have h₁:=h.zdh ha ta
  have h₂:=g.zdh hb tb
  have hh : |((a.c-b.c:ℤ):ℝ)| < 1:=by
    push_cast
    rw [show (a.c:ℝ)-b.c=(x+a.c)-(x+b.c) by ring]
    have ht:=abs_sub_le (x+(a.c:ℝ)) 0 (x+b.c)
    rw [sub_zero,zero_sub,abs_neg] at ht
    linarith only [ht,h₁,h₂]
  by_contra hne
  have ho: (1:ℝ) ≤ |((a.c-b.c:ℤ):ℝ)| :=by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
  exact hh.not_ge ho
end za.Full
end
noncomputable section
namespace za.Full
variable {d L W n m r s t u:ℕ} {x y z:ℝ} {a b:Step} {A B:ℤ}
lemma Motion.reduced (h:Motion d x a y) (g:Motion d x b z) (hc:a.c= b.c)
    (ht:a.t/W= b.t/W) (hr:a.r/W= b.r/W) :
    (2:ℝ)^(b.t % W)*3^(a.r % W)*y=2^(a.t % W)*3^(b.r % W)*z:=by
  have he: (2:ℝ)^b.t*(3^a.r*y)=2^a.t*(3^b.r*z):=by
    rw [h.link,g.link,hc,mul_left_comm]
  have hw (k:ℝ) (i:ℕ):k^i= k^(i % W)*k^(W*(i/W)):=by
    rw [← pow_add,Nat.mod_add_div]
  rw [hw _ b.t,hw _ a.r,hw _ a.t,hw _ b.r,ht,hr] at he
  apply mul_left_cancel₀ (by positivity: (2:ℝ)^(W*(b.t/W))*3^(W*(b.r/W))≠0)
  convert he using 1 <;> ring
lemma Clue.zg (h:Clue L W y n A) (hw:0< W)
    (ht:t≤2*W) (hr:r≤ W) :
    4 * |((2^t*3^r*A:ℤ):ℝ)-2^t*3^r*(2^n*y)| ≤ 1:=by
  push_cast
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity: (0:ℝ)<2^t*3^r),
    abs_sub_comm,← mul_assoc]
  refine le_trans ?_ h.error
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h3:=zbo r
  have h4: (4:ℝ)=2^2:=by norm_num
  rw [h4]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3
    (by positivity: (0:ℝ)≤2^t)) (by norm_num: (0:ℝ)≤2^2)) ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)
lemma Clue.zmm (h:Clue L W y n A) (g:Clue L W z m B) (hw:0< W)
    (ht:t≤ W) (hu:u≤ W) (hr:r≤ W) (hs:s≤ W)
    (he: (2:ℝ)^u*3^r*y=2^t*3^s*z) :
    (2:ℤ)^(m+u)*3^r*A=2^(n+t)*3^s*B:=by
  have h₁:=h.zg hw (show m+u≤2*W by have:=g.span; omega) hr
  have h₂:=g.zg hw (show n+t≤2*W by have:=h.span; omega) hs
  have hc: (2:ℝ)^(m+u)*3^r*(2^n*y)=2^(n+t)*3^s*(2^m*z):=by
    rw [pow_add,pow_add]
    linear_combination (2:ℝ)^m*2^n*he
  rw [hc] at h₁
  by_contra hne
  have hn:=Int.one_le_abs (sub_ne_zero.mpr hne)
  have hf: (1:ℝ) ≤ |((2^(m+u)*3^r*A:ℤ):ℝ)-((2^(n+t)*3^s*B:ℤ):ℝ)| :=
    by exact_mod_cast hn
  have hb:=abs_sub_le ((2^(m+u)*3^r*A:ℤ):ℝ)
    (2^(n+t)*3^s*(2^m*z)) ((2^(n+t)*3^s*B:ℤ):ℝ)
  rw [abs_sub_comm] at h₂
  linarith only [h₁,h₂,hb,hf]
lemma zfX (h : ¬ (3:ℤ)^L∣ A) (hm:r ≡ s [MOD L])
    (he: (2:ℤ)^u*3^r*A=2^t*3^s*B):s≤ r:=by
  by_contra! hn
  have hL:=Nat.le_of_dvd (Nat.sub_pos_of_lt hn) ((Nat.modEq_iff_dvd' hn.le).mp hm)
  have hd: (3:ℤ)^(r+L)∣2^u*3^r*A:=by
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow _ (by omega:r+L≤ s)) _) _
  rw [pow_add,mul_comm ((2:ℤ)^u),mul_assoc] at hd
  exact h ((prime23.symm.pow).dvd_of_dvd_mul_left
    (Int.dvd_of_mul_dvd_mul_left (by positivity) hd))
lemma Clue.zkk (h:Clue L W y n A) (g:Clue L W z m B) (hw:0< W)
    (ht:t≤ W) (hu:u≤ W) (hr:r≤ W) (hs:s≤ W)
    (hm:r ≡ s [MOD L]) (he: (2:ℝ)^u*3^r*y=2^t*3^s*z) :
    r= s:=by
  have hem:=h.zmm g hw ht hu hr hs he
  exact le_antisymm (zfX g.order hm.symm hem.symm) (zfX h.order hm hem)
lemma zid (h: (1:ℝ)≤2^L * |y|) (g : |z| ≤ (2:ℝ)^d)
    (hm:u ≡ t [MOD L+d+1]) (he: (2:ℝ)^u*y=2^t*z):u≤ t:=by
  apply hm.le_of_lt_add
  by_contra! hn
  have hc:=congrArg abs he
  rw [abs_mul,abs_mul,abs_of_pos (by positivity: (0:ℝ)<2^u),
    abs_of_pos (by positivity: (0:ℝ)<2^t)] at hc
  have h₁:=mul_le_mul_of_nonneg_left g (by positivity: (0:ℝ)≤2^t)
  rw [← hc,← pow_add] at h₁
  have h₂:=mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num: (1:ℝ)≤2) hn) (abs_nonneg y)
  have h₃:=mul_le_mul_of_nonneg_left h (by positivity: (0:ℝ)≤2^(t+d))
  rw [show t+(L+d+1)=(t+d)+L+1 by omega,pow_succ,pow_add (2:ℝ) (t+d)] at h₂
  linarith only [h₁,h₂,h₃,show (0:ℝ)<2^(t+d) by positivity]
end za.Full
end
noncomputable section
namespace za.Full
structure Tag where
  timeLo:ℕ
  timeHi:ℕ
  countHi:ℕ
  countLo:ℕ
deriving DecidableEq
def encode (d L W:ℕ) (b:Step):Tag :=
  ⟨b.t % (L+d+1),b.t/W,b.r/W,(b.r % W) % L⟩
def Lights (d L W:ℕ) (x:ℝ):Prop :=
  ∃ s b u a,NearSight d L x s b∧ FarSight d W x u a∧ Ordered s b u a
variable {d L W M:ℕ} {x y z:ℝ} {a b:Step}
lemma Lights.zgw (h:Lights d L W x) (hx : |x| ≤ (2:ℝ)^d) :
    ∃ n A,Clue L W x n A:=by
  obtain ⟨s,b,u,a,hs,hu,ho⟩:=h
  exact ⟨_,_,znh hs hu hx ho⟩
lemma zpH (h:Motion d x a y) (g:Motion d x b z)
    (ha:zn a) (hb:zn b) (ta:8*(2+d)≤ a.t) (tb:8*(2+d)≤ b.t)
    (hw:0< W) (hy:Lights d L W y) (hz:Lights d L W z)
    (he:encode d L W a= encode d L W b) :
    a.t= b.t∧ a.r= b.r∧ a.c= b.c∧ y= z:=by
  have hc:=h.zju g ha hb ta tb
  simp only [encode,Tag.mk.injEq] at he
  obtain ⟨ht,htw,hrw,hr⟩:=he
  have ht':a.t ≡ b.t [MOD L+d+1]:=ht
  have hr':a.r % W ≡ b.r % W [MOD L]:=hr
  obtain ⟨n,A,hA⟩:=hy.zgw h.small
  obtain ⟨m,B,hB⟩:=hz.zgw g.small
  have hrr:=hA.zkk hB hw (Nat.mod_lt _ hw).le (Nat.mod_lt _ hw).le
    (Nat.mod_lt _ hw).le (Nat.mod_lt _ hw).le hr' (h.reduced g hc htw hrw)
  have heq:a.r= b.r:=by
    calc
      a.r= a.r % W+W*(a.r/W):=(Nat.mod_add_div ..).symm
      _= b.r:=by rw [hrr,hrw,Nat.mod_add_div]
  have hh: (2:ℝ)^b.t*y=2^a.t*z:=by
    apply mul_left_cancel₀ (by positivity: (3:ℝ)^a.r≠0)
    rw [mul_left_comm,h.link,mul_left_comm ((3:ℝ)^a.r),heq,g.link,hc,mul_left_comm]
  have htt:a.t= b.t :=
    le_antisymm (zid hB.size h.small ht' hh.symm) (zid hA.size g.small ht'.symm hh)
  rw [htt] at hh
  exact ⟨htt,heq,hc,mul_left_cancel₀ (by positivity) hh⟩
def tags (d L M:ℕ):Finset Tag :=
  ((Finset.range (L+d+1) ×ˢ Finset.range M) ×ˢ (Finset.range M ×ˢ Finset.range L)).image
    fun p => ⟨p.1.1,p.1.2,p.2.1,p.2.2⟩
lemma zrc (d L M:ℕ): (tags d L M).card≤(L+d+1)*M*(M*L):=by
  refine Finset.card_image_le.trans ?_
  simp
lemma zkL (h:Motion d x b y) (hl:0< L) (hm:0< W) (ht:b.t< M*W) :
    encode d L W b∈ tags d L M:=by
  have ht':b.t/W< M:=(Nat.div_lt_iff_lt_mul hm).mpr ht
  have hr':b.r/W< M:=(Nat.div_le_div_right h.hits).trans_lt ht'
  exact Finset.mem_image.mpr ⟨((_,_),(_,_)),
    Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos (L+d))),
        Finset.mem_range.mpr ht'⟩,
       Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr',
        Finset.mem_range.mpr (Nat.mod_lt _ hl)⟩⟩,rfl⟩
end za.Full
end
noncomputable section
namespace za.Full
open Real
instance (b:Step):Decidable (zn b):=by unfold zn; infer_instance
def toll (b:Step):ℝ :=
  512*(1+log (1+(b.t:ℝ)))+if zn b then 0 else (b.t:ℝ)
def zD (s:List Step):ℝ:=(s.map toll).sum
lemma zaX (b:Step):0≤ toll b:=by
  have:=log_nonneg (by simp: (1:ℝ)≤1+b.t)
  unfold toll
  split <;> positivity
@[simp] lemma zjs:zD []=0:=rfl
@[simp] lemma zjr (b:Step) (s:List Step) :
    zD (b::s)= toll b+zD s:=rfl
@[simp] lemma zfd (s u:List Step) :
    zD (s ++ u)= zD s+zD u:=by simp [zD]
lemma zaK (s:List Step):0≤ zD s:=by
  induction s with
  | nil => exact le_rfl
  | cons b _ ih => exact add_nonneg (zaX b) ih
lemma zaF: (1:ℝ)/2≤ log 2:=by
  convert one_sub_inv_le_log_of_pos (by norm_num: (0:ℝ)<2) using 1
  norm_num
variable {X Y p:ℕ} {b:Step} {s u:List Step}
lemma zmd (hX:2^(2*p)≤ X)
    (h:zn b→ b.t<256*X) :
    p*(log (↑X+(b.t:ℝ))-log X)≤ toll b:=by
  have hX':0<(X:ℝ):=Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hX)
  have h1:=log_nonneg (by simp: (1:ℝ)≤1+b.t)
  have h2:0≤((b.t:ℝ)/X):=by positivity
  have he:log (↑X+(b.t:ℝ))-log X≤ b.t/(X:ℝ):=by
    rw [← log_div (by positivity) hX'.ne',add_div,div_self hX'.ne']
    linarith only [log_le_sub_one_of_pos (by positivity: (0:ℝ)<1+(b.t:ℝ)/X)]
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg p)).trans ?_
  have hpp:p≤2^p:=Nat.lt_two_pow_self.le
  have hpow:2^p*2^p≤ X:=by rw [← pow_add,← two_mul]; exact hX
  unfold toll
  by_cases hr:zn b
  · rw [if_pos hr]
    by_cases ht:2^p≤ b.t
    · have hm:log ((2:ℝ)^p)≤ log (1+(b.t:ℝ)) :=
        log_le_log (by positivity) (le_trans
          (show (2:ℝ)^p≤ b.t by exact_mod_cast ht) (by simp))
      rw [log_pow] at hm
      have hu: (b.t:ℝ)/X≤256 :=
        (div_le_iff₀ hX').mpr (by exact_mod_cast (h hr).le)
      linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg p),hm,
        mul_le_mul_of_nonneg_left zaF (Nat.cast_nonneg p)]
    · have hm: (p:ℝ)*b.t≤ X:=by
        exact_mod_cast ((Nat.mul_le_mul hpp (le_of_not_ge ht)).trans hpow)
      rw [← mul_div_assoc]
      linarith only [h1,(div_le_iff₀ hX').mpr
        (show (p:ℝ)*b.t≤1*X from by rwa [one_mul])]
  · rw [if_neg hr]
    have hp: (p:ℝ)≤ X:=by
      exact_mod_cast (hpp.trans ((pow_le_pow_right₀ (by decide:1≤(2:ℕ))
        (show p≤2*p by omega)).trans hX))
    have hm:=mul_le_mul_of_nonneg_right hp h2
    rw [mul_div_cancel₀ _ hX'.ne'] at hm
    linarith only [h1,hm]
def escape (X Y:ℕ) (s:List Step):Prop :=
  ∃ (u:List Step) (b:Step) (v:List Step),
    s= u ++ b::v∧ elapsed u< Y∧ zn b∧256*(X+elapsed u)≤ b.t
lemma zkR (h:escape X Y s) (v:List Step):escape X Y (s++v):=by
  obtain ⟨a,b,c,rfl,h₁,h₂,h₃⟩:=h
  exact ⟨a,b,c++v,by simp,h₁,h₂,h₃⟩
lemma znN (hX:2^(2*p)≤ X) (hY:Y≤ elapsed s)
    (h : ¬ escape X Y s) :
    p*(log (↑X+(Y:ℝ))-log X)≤ zD s:=by
  induction s generalizing X Y with
  | nil =>
    simp only [elapsed] at hY
    simp [Nat.eq_zero_of_le_zero hY]
  | cons b s ih =>
    rw [zjr]
    by_cases hy:Y=0
    · simpa [hy] using (add_nonneg (zaX b) (zaK s))
    have h₁:=zmd hX (b:=b) (fun hb => lt_of_not_ge fun ht =>
      h ⟨[],b,s,rfl,by simp [elapsed,Nat.pos_of_ne_zero hy],hb,by simpa [elapsed]⟩)
    have hx:0<(X:ℝ):=Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hX)
    by_cases hm:Y≤ b.t
    · have hs:=log_le_log (show (0:ℝ)< X+(Y:ℝ) by positivity)
        (add_le_add_right (Nat.cast_le.mpr hm) (X:ℝ))
      exact (mul_le_mul_of_nonneg_left (sub_le_sub hs (le_refl (log X))) (Nat.cast_nonneg p)).trans
        (h₁.trans (le_add_of_nonneg_right (zaK s)))
    have ht:2^(2*p)≤ X+b.t:=by omega
    have hs:Y-b.t≤ elapsed s:=by simp only [elapsed] at hY; omega
    have hf : ¬escape (X+b.t) (Y-b.t) s:=by
      rintro ⟨a,b',c,rfl,h₂,h₃,h₄⟩
      exact h ⟨b::a,b',c,rfl,by rw [elapsed]; omega,h₃,by rw [elapsed]; omega⟩
    have h₂:=ih ht hs hf
    rw [Nat.cast_add,Nat.cast_sub (by omega:b.t≤ Y),
      show (X:ℝ)+b.t+(Y-(b.t:ℝ))= X+(Y:ℝ) by ring] at h₂
    linarith only [h₁,h₂]
lemma znM (hX:2^(2*p)≤ X) (hY:X*2^p≤ elapsed s)
    (h : ¬escape X (X*2^p) s): (p:ℝ)^2/2≤ zD s:=by
  have hs:=znN hX hY h
  have hp:0<(X:ℝ):=Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hX)
  have he:log ((X:ℝ)*2^p)≤ log (↑X+((X*2^p:ℕ):ℝ)) :=
    log_le_log (by positivity) (by push_cast; simp)
  rw [log_mul hp.ne' (by positivity),log_pow] at he
  linarith only [hs,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg p),
    mul_le_mul_of_nonneg_left zaF (sq_nonneg (p:ℝ))]
end za.Full
end
noncomputable section
namespace za.Full
open Real
open scoped Classical
def missCost (X p:ℕ):List Step→ℝ
  | [] => 0
  | b::s => (if X*2^p≤ b.t ∧ ¬escape X (X*2^p) s then 1 else 0)+missCost X p s
variable {X Y p:ℕ} {b:Step} {s u:List Step}
lemma znA (h:elapsed s< X*2^p):missCost X p s=0:=by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [elapsed] at h
    rw [missCost,if_neg (by omega : ¬(X*2^p≤ b.t ∧ ¬escape X (X*2^p) s)),
      ih (by omega),zero_add]
lemma zoG (hX:2^(2*p)≤ X) (s:List Step) :
    ∃ a v,s= a ++ v∧(X*2^p≤ elapsed a∨ v = []) ∧
      missCost X p s*((p:ℝ)^2/2)≤(p:ℝ)^2/2+zD v:=by
  induction s with
  | nil =>
    refine ⟨[],[],rfl,Or.inr rfl,?_⟩
    simp only [missCost,zjs,zero_mul,add_zero]
    positivity
  | cons b s ih =>
    obtain ⟨a,v,rfl,hen,hc⟩:=ih
    rw [missCost]
    split
    next hg =>
      refine ⟨[b],a++v,rfl,Or.inl (by simpa [elapsed] using hg.1),?_⟩
      by_cases hY:X*2^p≤ elapsed a
      · have hd:=znM hX hY (fun h => hg.2 (zkR h v))
        rw [zfd]
        linarith only [hd,hc]
      · have hv:=hen.resolve_left hY
        subst v
        rw [List.append_nil,znA (lt_of_not_ge hY),add_zero,one_mul]
        exact le_add_of_nonneg_right (zaK a)
    next =>
      refine ⟨b::a,v,rfl,hen.imp_left (fun h => h.trans (Nat.le_add_left ..)),?_⟩
      rw [zero_add]
      exact hc
lemma znz (hX:2^(2*p)≤ X) (s:List Step) :
    missCost X p s*((p:ℝ)^2/2)≤(p:ℝ)^2/2+zD s:=by
  obtain ⟨a,v,rfl,_,hc⟩:=zoG hX s
  rw [zfd]
  exact hc.trans (by linarith only [zaK a])
lemma zgX (hp:0< p) (hX:2^(2*p)≤ X) (s:List Step) :
    p*missCost X p s≤ p+(2:ℝ)/p*zD s:=by
  have h:=znz hX s
  apply le_of_mul_le_mul_left _ (by positivity: (0:ℝ)< p)
  rw [mul_add,← mul_assoc (p:ℝ) (2/p),mul_div_cancel₀ _ (by positivity)]
  linarith only [h]
def scaleMiss (p:ℕ) (s:List Step):ℝ :=
  missCost (2^(2*p)) p s + ∑ i∈ Finset.range 64,missCost (2^((63+i)*p)) p s
lemma zpZ (hp:0< p) (s:List Step) :
    p*scaleMiss p s≤65*(p+(2:ℝ)/p*zD s):=by
  unfold scaleMiss
  rw [mul_add,Finset.mul_sum]
  have hm:=zgX hp le_rfl s
  have hs : ∑ i∈ Finset.range 64,p*missCost (2^((63+i)*p)) p s ≤
      ∑ _i∈ Finset.range 64,(p+(2:ℝ)/p*zD s):=by
    apply Finset.sum_le_sum
    intro i _
    apply zgX hp
    exact pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right p (by omega))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat] at hs
  linarith only [hm,hs]
end za.Full
end
noncomputable section
namespace za.Full
open Real Finset
def smallRange (p:ℕ):=2^(3*p+2)
def start (p i:ℕ):=2^((63+i)*p)
def edge (p i:ℕ):=start p i*2^p
def levels (p i:ℕ):=Icc ((63+i)*p) ((63+i)*p+p+2)
def Fit (p i:ℕ) (s:List Step):Prop :=
  escape (2^(2*p)) (2^(2*p)*2^p) s∧ escape (start p i) (edge p i) s
variable {d p i X Y:ℕ} {x y z:ℝ} {s u:List Step} {b:Step}
lemma zeE (p i:ℕ):2^(2*p)≤ start p i :=
  pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right _ (by omega))
lemma zkS {A B:ℕ} (ha:A≤ X) (hs:escape A B s)
    (hb:escape X Y s) :
    ∃ v c u b w,s= u ++ b :: w∧(∃ w',s= v ++ c :: w')∧ Ordered v c u b ∧
      elapsed v< B∧ zn c∧256*(A+elapsed v)≤ c.t ∧
      elapsed u< Y∧ zn b∧256*(X+elapsed u)≤ b.t:=by
  obtain ⟨u,b,w,rfl,hu,hb,ht⟩:=hb
  obtain ⟨v,c,w',he,hv,hc,hq⟩:=hs
  rcases List.append_eq_append_iff.mp he with ⟨l,rfl,_⟩ | ⟨l,hl,hv'⟩
  · have heu:elapsed u< B:=by rw [zdn] at hv; omega
    exact ⟨u,b,u,b,w,rfl,⟨w,rfl⟩,Or.inl ⟨rfl,rfl⟩,heu,hb,by omega,hu,hb,ht⟩
  · refine ⟨v,c,u,b,w,rfl,⟨w',he⟩,?_,hv,hc,hq,hu,hb,ht⟩
    cases l with
    | nil =>
      simp only [List.append_nil] at hl
      simp only [List.nil_append,List.cons.injEq] at hv'
      exact Or.inl ⟨hl.symm,hv'.1⟩
    | cons a l =>
      simp only [List.cons_append,List.cons.injEq] at hv'
      exact Or.inr ⟨l,by rw [hl,hv'.1]⟩
lemma Tape.sees {v:List Step} (h:Tape d x (u ++ b::v) y)
    (hb:zn b):Sees d x u b:=by
  obtain ⟨w,hu,hb'⟩:=h.cut
  cases hb' with
  | cons e _ => exact ⟨hb,w,_,hu,e⟩
lemma znK (hd:d≤2^p) (h:Sees d x s b)
    (hs:elapsed s<2^(2*p)*2^p) (hb:256*(2^(2*p)+elapsed s)≤ b.t) :
    NearSight d (smallRange p) x s b:=by
  have h₁:d≤2^(2*p) :=
    hd.trans (pow_le_pow_right₀ (by decide) (by omega))
  have h₂:2^(2*p)≤2^(2*p)*2^p:=Nat.le_mul_of_pos_right _ (by positivity)
  have h₃:0<(2:ℕ)^(2*p):=by positivity
  have he:smallRange p=2^(2*p)*2^p*4:=by
    unfold smallRange
    rw [show 3*p+2=2*p+p+2 by omega,pow_add,pow_add]
    rfl
  exact ⟨h,by omega,by omega⟩
lemma zlb (hd:d≤2^p) (h:Sees d x s b)
    (hs:elapsed s< edge p i) (hb:256*(start p i+elapsed s)≤ b.t) :
    ∃ e∈ levels p i,FarSight d (2^e) x s b:=by
  let Q:=start p i+elapsed s
  have hq:0< Q:=by unfold Q start; positivity
  let e:=Nat.log 2 Q+1
  have he:Q<2^e:=Nat.lt_pow_succ_log_self (by decide) _
  have hu:2^e≤2*Q:=by
    unfold e
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hq.ne')
  have hl:start p i≤ Q:=Nat.le_add_right _ _
  have h₁:d≤ start p i:=hd.trans ((pow_le_pow_right₀ (by decide)
    (show p≤2*p by omega)).trans (zeE p i))
  have h₂:start p i≤ edge p i:=Nat.le_mul_of_pos_right _ (by positivity)
  have hb':Q<2^((63+i)*p+p+1):=by
    rw [pow_succ,pow_add]
    change Q< edge p i*2
    unfold Q
    omega
  refine ⟨e,mem_Icc.mpr ⟨?_,?_⟩,h,?_,?_⟩
  · have hy:=Nat.log_mono_right (b:=2) hl
    rw [start,Nat.log_pow (by decide)] at hy
    unfold e
    omega
  · have hy:=Nat.log_lt_of_lt_pow hq.ne' hb'
    unfold e
    omega
  · unfold Q at he
    omega
  · unfold Q at hu
    omega
lemma Tape.locate (h:Tape d x s y) (hd:d≤2^p) (f:Fit p i s) :
    ∃ e∈ levels p i,Lights d (smallRange p) (2^e) x:=by
  obtain ⟨v,c,u,b,w,hu,⟨w',hv⟩,ho,hv₁,hc,hv₂,hu₁,hb,hu₂⟩ :=
    zkS (zeE p i) f.1 f.2
  have hv':Tape d x (v ++ c::w') y:=hv ▸ h
  have hu':Tape d x (u ++ b::w) y:=hu ▸ h
  have hnear:=znK hd (hv'.sees hc) hv₁ hv₂
  obtain ⟨e,he,hfar⟩:=zlb hd (hu'.sees hb) hu₁ hu₂
  exact ⟨e,he,v,c,u,b,hnear,hfar,ho⟩
end za.Full
end
noncomputable section
namespace za.Full
open Finset
def bucket (p i:ℕ) (b:Step):Prop :=
  edge p i≤ b.t∧ b.t< edge p (i+1)
def cards (d p i:ℕ):Finset (ℕ × Tag) :=
  levels p i ×ˢ tags d (smallRange p) (2^(2*p))
def Supported (d p i:ℕ) (x:ℝ) (b:Step) (y:ℝ):Prop :=
  Motion d x b y∧ zn b∧ bucket p i b∧∃ s z,Tape d y s z∧ Fit p i s
def Matches (d p:ℕ) (b:Step) (y:ℝ) (c:ℕ × Tag):Prop :=
  c.2= encode d (smallRange p) (2^c.1) b∧ Lights d (smallRange p) (2^c.1) y
variable {d p i:ℕ} {x y z:ℝ} {a b:Step}
lemma zch (p i:ℕ):edge p i=2^((64+i)*p):=by
  unfold edge start
  rw [← pow_add,show (63+i)*p+p=(64+i)*p by ring]
lemma zkH (p i:ℕ):edge p (i+1)=2^(2*p)*start p i:=by
  rw [zch,start,← pow_add,show (64+(i+1))*p=2*p+(63+i)*p by ring]
lemma bucket.large (h:bucket p i b) (hp:0< p) (hd:d≤2^p) :
    8*(2+d)≤ b.t:=by
  have h₁:2≤(2:ℕ)^p:=by
    exact le_trans (by decide:2≤2^1) (pow_le_pow_right₀ (by decide) hp)
  have h₂:p+4≤(64+i)*p:=by
    have:=Nat.mul_le_mul_right p (by omega:64≤64+i)
    omega
  refine le_trans ?_ h.1
  rw [zch]
  refine le_trans ?_ (pow_le_pow_right₀ (by decide: (1:ℕ)≤2) h₂)
  rw [pow_add]
  omega
lemma zjt (hp:0< p) (hd:d≤2^p) (i:ℕ) :
    (cards d p i).card≤2^(18*p):=by
  have hl: (levels p i).card≤2^(p+2):=by
    rw [levels,Nat.card_Icc,pow_add]
    have:=Nat.lt_two_pow_self (n:=p)
    omega
  have hs:smallRange p+d+1≤2^(3*p+3):=by
    have ht:2^(p+1)≤(2:ℕ)^(3*p+2):=pow_le_pow_right₀ (by decide) (by omega)
    have hpos:0<(2:ℕ)^p:=by positivity
    rw [pow_succ] at ht
    rw [smallRange,show 3*p+3=3*p+2+1 by omega,pow_succ (2:ℕ) (3*p+2)]
    omega
  rw [cards,card_product]
  refine (Nat.mul_le_mul hl (zrc ..)).trans ?_
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ hs))).trans ?_
  unfold smallRange
  simp only [← pow_add]
  exact pow_le_pow_right₀ (by decide) (by omega)
lemma Supported.zme (h:Supported d p i x b y) (hd:d≤2^p) :
    ∃ c∈ cards d p i,Matches d p b y c:=by
  obtain ⟨h,_,hb,s,z,hs,hf⟩:=h
  obtain ⟨e,he,hl⟩:=hs.locate hd hf
  have hm:b.t<2^(2*p)*2^e:=by
    have ht:=hb.2
    rw [zkH] at ht
    exact ht.trans_le (Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by decide)
      (mem_Icc.mp he).1))
  exact ⟨(e,encode d (smallRange p) (2^e) b),mem_product.mpr ⟨he,
    zkL h (by unfold smallRange; positivity) (by positivity) hm⟩,rfl,hl⟩
lemma Supported.decode (h:Supported d p i x a y) (g:Supported d p i x b z)
    (hp:0< p) (hd:d≤2^p) {c:ℕ × Tag}
    (ha:Matches d p a y c) (hb:Matches d p b z c) :
    a= b∧ y= z:=by
  obtain ⟨ht,hr,hc,he⟩:=zpH h.1 g.1 h.2.1 g.2.1
    (h.2.2.1.large hp hd) (g.2.2.1.large hp hd) (by positivity)
    ha.2 hb.2 (ha.1.symm.trans hb.1)
  exact ⟨by cases a; cases b; congr,he⟩
lemma zjz (hp:0< p) (hd:d≤2^p) (S:Finset Step)
    (h:∀ b∈ S,∃ y,Supported d p i x b y):S.card≤2^(18*p):=by
  classical
  have hs:∀ b:Step,∃ c:ℕ × Tag,b∈ S →
      c∈ cards d p i∧∃ y,Supported d p i x b y∧ Matches d p b y c:=by
    intro b
    by_cases hb:b∈ S
    · obtain ⟨y,hy⟩:=h b hb
      obtain ⟨c,hc,he⟩:=hy.zme hd
      exact ⟨c,fun _ => ⟨hc,y,hy,he⟩⟩
    · exact ⟨(0,⟨0,0,0,0⟩),fun he => (hb he).elim⟩
  choose f hf using hs
  refine le_trans (card_le_card_of_injOn f (fun b hb => (hf b hb).1) ?_)
    (zjt hp hd i)
  intro a ha b hb he
  obtain ⟨_,u,hu,hu'⟩:=hf a ha
  obtain ⟨_,v,hv,hv'⟩:=hf b hb
  rw [he] at hu'
  exact (hu.decode hv hp hd hu' hv').1
end za.Full
end
noncomputable section
namespace za.Full
open Real Finset
open scoped Classical
def ht (b:Step):=Nat.log 2 b.t
def band (h:ℕ):=Nat.log 2 (h/64)
def unitSize (h:ℕ):=2^band h
def lane (h:ℕ):=h/unitSize h-64
variable {b:Step} {p i h k l:ℕ} {s:List Step}
lemma zcS (h:ℕ):0< unitSize h:=by unfold unitSize; positivity
lemma zjb {m n:ℕ} (h:m≤ n):band m≤ band n :=
  Nat.log_mono_right (Nat.div_le_div_right h)
lemma zeY (hh:64*2^k≤ h):k≤ band h:=by
  have hs:2^k≤ h/64:=(Nat.le_div_iff_mul_le (by decide:0<64)).mpr
    (by rw [Nat.mul_comm]; exact hh)
  have:=Nat.log_mono_right (b:=2) hs
  rwa [Nat.log_pow (by decide)] at this
lemma zbR (hh:64≤ h):64*unitSize h≤ h∧ h<128*unitSize h:=by
  have hs:0< h/64:=Nat.div_pos hh (by decide)
  have h₁:unitSize h≤ h/64:=Nat.pow_log_le_self _ hs.ne'
  have h₂:h/64< unitSize h*2:=by
    simpa only [unitSize,band,pow_succ] using Nat.lt_pow_succ_log_self
      (show 1<(2:ℕ) by decide) (h/64)
  omega
lemma zdB (hh:64≤ h) :
    lane h<64∧(64+lane h)*unitSize h≤ h∧ h<(64+(lane h+1))*unitSize h:=by
  have hp:=zcS h
  have hi:64≤ h/unitSize h:=(Nat.le_div_iff_mul_le hp).mpr (zbR hh).1
  have hj:h/unitSize h<128:=(Nat.div_lt_iff_lt_mul hp).mpr (zbR hh).2
  unfold lane
  refine ⟨by omega,(Nat.le_div_iff_mul_le hp).mp (by omega),
    (Nat.div_lt_iff_lt_mul hp).mp (by omega)⟩
lemma zfc (hh:64≤ ht b):bucket (unitSize (ht b)) (lane (ht b)) b:=by
  have h₀:b.t≠0:=by intro he; simp [ht,he] at hh
  obtain ⟨_,h₁,h₂⟩:=zdB hh
  rw [bucket,zch,zch]
  exact ⟨(pow_le_pow_right₀ (by decide: (1:ℕ)≤2) h₁).trans (Nat.pow_log_le_self _ h₀),
    (Nat.lt_pow_succ_log_self (by decide:1<(2:ℕ)) b.t).trans_le
      (pow_le_pow_right₀ (by decide) h₂)⟩
lemma zkE (h:k≤ l) :
    (∑ j∈ Icc k l,(2:ℝ)^j)≤2^(l+1):=by
  induction l,h using Nat.le_induction with
  | base =>
    simp only [Icc_self,sum_singleton]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  | succ l h ih =>
    rw [sum_Icc_succ_top (by omega),pow_succ (2:ℝ) (l+1)]
    linarith only [ih]
lemma zkC (h:k≤ l) :
    (∑ j∈ Icc k l,(2:ℝ)/2^j)+2/2^l=4/2^k:=by
  induction l,h using Nat.le_induction with
  | base =>
    simp only [Icc_self,sum_singleton]
    ring
  | succ l h ih =>
    rw [sum_Icc_succ_top (by omega),pow_succ]
    trans (∑ j∈ Icc k l,(2:ℝ)/2^j)+2/2^l
    · ring
    · exact ih
def loss (k l:ℕ) (s:List Step):ℝ :=
  ∑ j∈ Icc k l,(2:ℝ)^j*scaleMiss (2^j) s
lemma znc (h:k≤ l) (s:List Step) :
    loss k l s≤65*(2^(l+1)+(4:ℝ)/2^k*zD s):=by
  unfold loss
  refine le_trans (sum_le_sum (g:=fun j:ℕ => 65*((2:ℝ)^j+2/2^j*zD s))
    (fun j _ => ?_)) ?_
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      (zpZ (p:=2^j) (by positivity) s)
  rw [← mul_sum,sum_add_distrib,← sum_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (zkE h)
    (mul_le_mul_of_nonneg_right
      (by linarith only [zkC h,show (0:ℝ)≤2/2^l by positivity])
      (zaK s))) (by norm_num)
lemma zbF (X p:ℕ) (b:Step) (s:List Step) :
    missCost X p s≤ missCost X p (b::s):=by
  rw [missCost]
  split <;> linarith
lemma zhD (p:ℕ) (b:Step) (s:List Step) :
    scaleMiss p s≤ scaleMiss p (b::s) :=
  add_le_add (zbF ..) (sum_le_sum fun _ _ => zbF ..)
lemma zqa (hi:i<64) (hb:bucket p i b) (hf : ¬Fit p i s) :
    1+scaleMiss p s≤ scaleMiss p (b::s):=by
  unfold scaleMiss
  by_cases hn:escape (2^(2*p)) (2^(2*p)*2^p) s
  · have hg : ¬escape (start p i) (edge p i) s:=fun he => hf ⟨hn,he⟩
    let g (j:ℕ):=missCost (start p j) p (b::s)-missCost (start p j) p s
    have hl:1 ≤ ∑ j∈ range 64,g j:=by
      refine le_trans ?_ (single_le_sum (f:=g) (fun j _ => sub_nonneg.mpr (zbF ..))
        (mem_range.mpr hi))
      have hr:start p i*2^p≤ b.t ∧ ¬escape (start p i) (start p i*2^p) s:=⟨hb.1,hg⟩
      simp [g,missCost,hr.1,hr.2]
    unfold g start at hl
    rw [sum_sub_distrib] at hl
    linarith only [hl,zbF (2^(2*p)) p b s]
  · have ht:2^(2*p)*2^p≤ b.t:=(Nat.mul_le_mul_right _ (zeE p i)).trans hb.1
    rw [missCost,if_pos (And.intro ht hn),← add_assoc]
    exact add_le_add le_rfl (sum_le_sum fun _ _ => zbF ..)
end za.Full
end
noncomputable section
namespace za.Full
open Real Finset
open scoped Classical
def Eligible (k:ℕ) (b:Step):Prop:=64*2^k≤ ht b
def Lit (b:Step) (s:List Step):Prop:=Fit (unitSize (ht b)) (lane (ht b)) s
def zas (k:ℕ):List Step→ℝ
  | [] => 0
  | b::s => (if Eligible k b ∧ ¬Lit b s then (ht b:ℝ) else 0)+zas k s
lemma zne (k l:ℕ) (b:Step) (s:List Step) :
    loss k l s≤ loss k l (b::s) :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (zhD ..) (by positivity)
lemma Eligible.lower {k:ℕ} {b:Step} (h:Eligible k b):64≤ ht b :=
  (Nat.le_mul_of_pos_right _ (by positivity:0<(2:ℕ)^k)).trans h
lemma znd {k l:ℕ} {s:List Step} {b:Step}
    (h:Eligible k b) (hl:band (ht b)≤ l) (hf : ¬Lit b s) :
    (ht b:ℝ)+128*loss k l s≤128*loss k l (b::s):=by
  have hi:=h.lower
  have hm:=zqa (zdB hi).1 (zfc hi) hf
  have hj:band (ht b)∈ Icc k l:=mem_Icc.mpr ⟨zeY h,hl⟩
  have hp: ((unitSize (ht b):ℕ):ℝ)=2^band (ht b):=by
    simp only [unitSize,Nat.cast_pow,Nat.cast_ofNat]
  have hq: (ht b:ℝ)≤128*(unitSize (ht b):ℝ):=by
    exact_mod_cast (zbR hi).2.le
  let F (j:ℕ):=(2:ℝ)^j*scaleMiss (2^j) (b::s)-2^j*scaleMiss (2^j) s
  have he: (unitSize (ht b):ℝ) ≤ ∑ j∈ Icc k l,F j:=by
    refine le_trans ?_ (single_le_sum (f:=F) (fun j _ => sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (zhD ..) (by positivity))) hj)
    unfold F
    rw [hp,← mul_sub]
    apply le_mul_of_one_le_right (by positivity)
    exact le_sub_iff_add_le.mpr hm
  unfold F at he
  rw [sum_sub_distrib] at he
  unfold loss
  linarith only [he,hq]
lemma zfW {k l:ℕ} {s:List Step}
    (hl:∀ b∈ s,band (ht b)≤ l) :
    zas k s≤128*loss k l s:=by
  induction s with
  | nil => simp [zas,loss,scaleMiss,missCost]
  | cons b s ih =>
    have hs:=ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    rw [zas]
    split
    next h =>
      exact (add_le_add le_rfl hs).trans (znd h.1 (hl b (by simp)) h.2)
    next =>
      rw [zero_add]
      exact hs.trans (mul_le_mul_of_nonneg_left (zne ..) (by norm_num))
lemma zkJ {s:List Step} {b:Step} (h:b∈ s):b.t≤ elapsed s:=by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    rw [elapsed]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · exact (ih h).trans (Nat.le_add_left ..)
lemma zkT (k:ℕ) (s:List Step) :
    zas k s ≤
      16640*(1+Nat.log 2 (elapsed s):ℝ)+33280/(2:ℝ)^k*zD s:=by
  let m:=Nat.log 2 (elapsed s)
  have hm (b:Step) (hb:b∈ s):band (ht b)≤ band m :=
    zjb (Nat.log_mono_right (zkJ hb))
  by_cases h:k≤ band m
  · have he:=(zfW (k:=k) hm).trans
      (mul_le_mul_of_nonneg_left (znc h s) (by norm_num))
    have ht: (2:ℝ)^band m≤ m+1:=by
      have hy: (2:ℕ)^band m≤ m+1:=(Nat.pow_log_le_add_one 2 (m/64)).trans (by omega)
      exact_mod_cast hy
    rw [pow_succ] at he
    change _≤16640*(1+(m:ℝ))+_/_*_
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he,ht]
  · have he:=zfW (k:=k) hm
    rw [loss,Icc_eq_empty_of_lt (lt_of_not_ge h),sum_empty,mul_zero] at he
    exact he.trans (by have:=zaK s; positivity)
lemma zjq {d k:ℕ} {x:ℝ} {p i:ℕ} (hp:0< p) (hpk:2^k≤ p)
    (hd:d≤2^(2^k)) (S:Finset Step)
    (h:∀ b∈ S,zn b∧ unitSize (ht b)= p∧ lane (ht b)= i∧ Eligible k b ∧
      ∃ y s z,Motion d x b y∧ Tape d y s z∧ Lit b s) :
    S.card≤2^(18*p):=by
  refine zjz (x:=x) (i:=i) hp (hd.trans (pow_le_pow_right₀ (by decide) hpk)) S ?_
  intro b hb
  obtain ⟨hr,rfl,rfl,he,y,s,z,hy,hs,hf⟩:=h b hb
  exact ⟨y,hy,hr,zfc he.lower,s,z,hs,hf⟩
end za.Full
end
noncomputable section
namespace za.Raw
open za.zd za.Prefix za.Full Finset Real
variable {m d t r:ℕ} {v u:Ring3 m}
def zk (v:Ring3 m):ℝ:=(v.valMinAbs:ℝ)/3^m
def zg (d:ℕ) (v:Ring3 m):ℝ:=2^d*zk v
lemma zba (v:Ring3 m) : |zk v| ≤ 1/2:=by
  have hh:=v.valMinAbs_mem_Ioc
  have h₁ : |v.valMinAbs| * 2≤((3^m:ℕ):ℤ):=by
    rw [show |v.valMinAbs| * 2 = |v.valMinAbs*2| by rw [abs_mul,abs_of_pos (by norm_num: (0:ℤ)<2)]]
    exact abs_le.mpr ⟨hh.1.le,hh.2⟩
  rw [zk,abs_div,abs_of_pos (by positivity: (0:ℝ)<3^m),
    div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast h₁
lemma zbj (d:ℕ) (v:Ring3 m) : |zg d v| ≤ 2^d:=by
  rw [zg,abs_mul,abs_of_pos (by positivity: (0:ℝ)<2^d)]
  exact mul_le_of_le_one_right (by positivity) ((zba v).trans (by norm_num))
lemma zbw (m:ℕ):Function.Injective (zk (m:=m)):=by
  intro u v he
  apply ZMod.valMinAbs_inj.mp
  unfold zk at he
  exact_mod_cast (div_left_inj' (by positivity: (3:ℝ)^m≠0)).mp he
lemma zhF (d m:ℕ):Function.Injective (zg d (m:=m)) :=
  fun _ _ h => zbw _ (mul_left_cancel₀ (by positivity: (2:ℝ)^d≠0) h)
lemma zbY (m:ℕ):zk (0:Ring3 m)=0:=by simp [zk,ZMod.valMinAbs_zero]
lemma zjv (h:v≠0):zk v≠0 :=
  fun e => h (zbw _ (e.trans (zbY _).symm))
structure OpenRun (d t:ℕ) (v:Ring3 m):Prop where
  pos:d≤ t
  grid:d∣ t
  nonzero:v≠0
  divides: (2:ℤ)^(t-d)∣ v.valMinAbs
structure Canonical (d t:ℕ) (v:Ring3 m):Prop extends OpenRun d t v where
  stop : ¬ (2:ℤ)^t∣ v.valMinAbs
lemma ziv {a:ℤ} (h:v.valMinAbs=(2:ℤ)^t*a) (r:ℕ) :
    advance t r v=(3:Ring3 m)^r*(a:Ring3 m):=by
  have he:v=(2:Ring3 m)^t*(a:Ring3 m):=by
    rw [← ZMod.coe_valMinAbs v,h]
    push_cast
    rfl
  apply zav t
  rw [zC,he,mul_left_comm]
lemma zex {a:ℤ} (ht:d≤ t)
    (h:v.valMinAbs=(2:ℤ)^(t-d)*a) (r:ℕ) :
    (2:Ring3 m)^d*advance t r v=(3:Ring3 m)^r*(a:Ring3 m):=by
  have he:advance (t-d) r v=(3:Ring3 m)^r*(a:Ring3 m):=ziv h r
  apply zav (t-d)
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel ht,zC,← he,zC]
lemma Canonical.motion (h:Canonical d t v) (hr:r≤ t) :
    ∃ c:ℤ,Motion d (zg d (advance t r v)) ⟨t,r,c⟩ (zg d v):=by
  obtain ⟨a,ha⟩:=h.divides
  let b:=(advance t r v).valMinAbs
  have hd: ((3^m:ℕ):ℤ)∣(3:ℤ)^r*a-2^d*b:=by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [show (b:Ring3 m)= advance t r v from ZMod.coe_valMinAbs _,
      zex h.pos ha,sub_self]
  obtain ⟨c,hc⟩:=hd
  have hn : ¬ (2:ℤ)^d∣ c:=by
    intro h₁
    have h₂: (2:ℤ)^d∣3^r*a :=
      (dvd_sub_left (dvd_mul_right _ _)).mp (hc.symm ▸ dvd_mul_of_dvd_right h₁ _)
    have h₃:=(prime23.pow).dvd_of_dvd_mul_left h₂
    exact h.stop (by
      rw [ha]
      simpa only [← pow_add,Nat.sub_add_cancel h.pos] using
        mul_dvd_mul_left ((2:ℤ)^(t-d)) h₃)
  refine ⟨c,h.pos,hr,hn,zbj _ _,?_⟩
  change (3:ℝ)^r*zg d v=2^t*(zg d (advance t r v)+(c:ℝ))
  have hf: (3:ℝ)^r*a-2^d*(b:ℝ)=3^m*c:=by exact_mod_cast hc
  have hp: (2:ℝ)^d*v.valMinAbs=2^t*(a:ℝ):=by
    rw [ha]
    push_cast
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le h.pos]
  unfold zg zk
  change (3:ℝ)^r*(2^d*((v.valMinAbs:ℝ)/3^m)) =
    2^t*(2^d*((b:ℝ)/3^m)+(c:ℝ))
  field_simp
  linear_combination (3:ℝ)^r*hp+(2:ℝ)^t*hf
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zd za.Prefix Finset Real
variable {d t r m B:ℕ} {v:Ring3 m}
lemma zhd (a:ℤ) (m:ℕ) :
    phase (a:Ring3 m)= Complex.exp ((a:ℂ)*(2*π*Complex.I)/(3:ℂ)^m):=by
  let q:=(a:Ring3 m)
  have he: ((3^m:ℕ):ℤ)∣ a-(q.val:ℤ):=by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact sub_self q
  obtain ⟨n,hn⟩:=he
  have hh: (a:ℂ)-(q.val:ℂ)=3^m*(n:ℂ):=by exact_mod_cast hn
  unfold phase
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-n,?_⟩
  change (q.val:ℂ)*_/_=_
  push_cast
  field_simp
  linear_combination-hh
lemma zou (n:ℕ) (v:Ring3 m) :
    phase (v*(n:Ring3 m))= Complex.exp
      (((zk v*n*(2*π):ℝ):ℂ)*Complex.I):=by
  have he:v*(n:Ring3 m)=((v.valMinAbs*n:ℤ):Ring3 m):=by
    rw [Int.cast_mul,ZMod.coe_valMinAbs,Int.cast_natCast]
  rw [he,zhd,zk]
  push_cast
  congr 1
  ring
def gap (d t:ℕ):=t-d-4
def cloud (d t r:ℕ):Block where
  t:=t
  r:=r
  alphabet:=(range (2^gap d t)).image (fun j => 2^d*j)
  inhabited:=⟨_,mem_image.mpr ⟨0,mem_range.mpr (by positivity),rfl⟩⟩
  distinguish:=by
    intro a ha b hb h
    obtain ⟨u,hu,rfl⟩:=mem_image.mp ha
    obtain ⟨w,hw,rfl⟩:=mem_image.mp hb
    by_cases ht:d≤ t
    · have hv:2^(gap d t)≤(2:ℕ)^(t-d) :=
        pow_le_pow_right₀ (by decide) (by unfold gap; omega)
      rw [show (2:ℕ)^t=2^d*2^(t-d) by rw [← pow_add,Nat.add_sub_of_le ht]] at h
      rw [(Nat.ModEq.mul_left_cancel' (by positivity) h).eq_of_lt_of_lt
        ((mem_range.mp hu).trans_le hv) ((mem_range.mp hw).trans_le hv)]
    · have he:gap d t=0:=by unfold gap; omega
      simp [he] at hu hw
      rw [hu,hw]
lemma zfk (d t r:ℕ): (cloud d t r).alphabet.card=2^gap d t:=by
  simp only [cloud,card_image_of_injOn (show Function.Injective
    (fun j:ℕ => 2^d*j) from fun _ _ he => Nat.eq_of_mul_eq_mul_left (by positivity) he).injOn,
    card_range]
lemma zjL (hb:d+4≤ B) (ht:d+4≤ t) (h₁:t≤8*r) (h₂:2*r≤ t) :
    Row B (cloud d t r):=by
  refine ⟨(by change 0< t;omega),(by change r≤ t;omega),
    Or.inr ⟨h₁,h₂,?_,?_⟩⟩
  · rw [zfk,← pow_add]
    apply pow_le_pow_right₀ (by decide)
    change t≤ B+gap d t
    unfold gap
    omega
  · intro x hx
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hx
    change 2^d*j≤2^t
    exact (Nat.mul_le_mul_left _ (mem_range.mp hj).le).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ (by decide) (by unfold gap; omega))
lemma zjM (ht:8*(d+4)≤ t) (hr:2*r≤ t) :
    zT (cloud d t r)=0:=by
  rw [zT,max_eq_right_iff,sub_nonpos,size,zfk]
  push_cast
  change full r≤_
  rw [← show log ((3:ℝ)^r)= full r from log_pow _ _]
  apply log_le_log (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity: (0:ℝ)<2^(d+4))
  rw [← pow_add,show d+4+gap d t= t by unfold gap;omega,mul_comm]
  have he: (3:ℝ)^r*2^(t/8)≤2^t:=by
    apply le_of_pow_le_pow_left₀ (n:=4) (by positivity) (by norm_num)
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm r 4,pow_mul]
    have hh:=pow_le_pow_left₀ (by norm_num: (0:ℝ)≤3^4) (by norm_num: (3:ℝ)^4≤2^7) r
    rw [← pow_mul (2:ℝ)] at hh
    exact (mul_le_mul_of_nonneg_right hh (by positivity:0≤(2:ℝ)^((t/8)*4))).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega))
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega))
      (by positivity)) he
lemma zjK (h:OpenRun d t v) (ht:d+4≤ t)
    {n:ℕ} (hn:n<2^gap d t) :
    (1:ℝ)/2≤(phase (advance t 0 v*((2^d*n:ℕ):Ring3 m))).re:=by
  obtain ⟨a,ha⟩:=h.divides
  have hd: (2:Ring3 m)^d*advance t 0 v= a:=by simpa using zex h.pos ha 0
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc,mul_comm _ ((2:Ring3 m)^d),
    hd,← Int.cast_natCast,← Int.cast_mul,zhd]
  let x:ℝ:=(a:ℝ)*n*(2*π)/3^m
  have he: ((↑(a*(n:ℤ)):ℂ)*(2*π*Complex.I))/(3:ℂ)^m=(x:ℂ)*Complex.I:=by
    unfold x
    push_cast
    ring
  rw [he,Complex.exp_ofReal_mul_I_re,← cos_pi_div_three,← cos_abs x]
  apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [pi_pos])
  have hs:=h.pos
  have hh:=zba v
  rw [zk,ha,abs_div,abs_of_pos (by positivity: (0:ℝ)<3^m)] at hh
  push_cast at hh
  rw [abs_mul,abs_of_pos (by positivity: (0:ℝ)<2^(t-d)),div_le_div_iff₀
    (by positivity) (by norm_num),one_mul] at hh
  have hu:16*(n:ℝ)≤2^(t-d):=by
    have hg: (n:ℝ)≤2^gap d t:=by exact_mod_cast hn.le
    rw [show t-d=4+gap d t by unfold gap;omega,pow_add]
    exact mul_le_mul (by norm_num) hg (by positivity) (by positivity)
  have hm:=mul_le_mul_of_nonneg_right hu (abs_nonneg (a:ℝ))
  unfold x
  rw [abs_div,abs_mul,abs_mul,abs_of_pos (by positivity: (0:ℝ)<2*π),
    abs_of_nonneg (Nat.cast_nonneg n: (0:ℝ)≤ n),abs_of_pos (by positivity: (0:ℝ)<3^m)]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right hm pi_pos.le,
    mul_le_mul_of_nonneg_right hh pi_pos.le,show 0≤π*(3:ℝ)^m by positivity]
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zd za.Prefix Finset Real
open scoped Classical
variable {m d B t r:ℕ} {v:Ring3 m}
def gate (d t:ℕ) (v:Ring3 m):ℝ:=if OpenRun d t v then 1 else 0
lemma zjJ (h:OpenRun d t v) (ht:d+4≤ t) (r:ℕ) :
    (1:ℝ)/2≤ level (cloud d t r) v:=by
  let p:=cloud d t r
  have hh (a:ℕ) (ha:a∈ p.alphabet) :
      (1:ℝ)/2≤(phase (advance p.t 0 v*(a:Ring3 m))).re:=by
    obtain ⟨n,hn,rfl⟩:=mem_image.mp ha
    exact zjK h ht (mem_range.mp hn)
  have he:size p*(1/2)≤(rawSum p (advance p.t 0 v)).re:=by
    rw [rawSum,Complex.re_sum]
    simpa only [sum_const,nsmul_eq_mul,size] using sum_le_sum hh
  rw [zbk,le_div_iff₀ (zv _),mul_comm]
  exact he.trans (Complex.re_le_norm _)
lemma zlK (hB:d+4≤ B) (ht:8*(d+4)≤ t)
    (hr₁:t≤8*r) (hr₂:2*r≤ t) (m:ℕ) (ε:ℝ) :
    Dom B ε t r (gate d t (m:=m)) (4*exp (rowPrice ε t)):=by
  have hn (v:Ring3 m):0≤ gate d t v:=by unfold gate; split <;> norm_num
  have he (v:Ring3 m):gate d t v≤4*level (cloud d t r) v^2:=by
    unfold gate
    split
    next hv =>
      have hh:=pow_le_pow_left₀ (by norm_num: (0:ℝ)≤1/2)
        (zjJ hv (by omega) r) 2
      linarith only [hh]
    next => positivity
  have hd:=Dom.single (ε:=ε) (zjL hB (by omega:d+4≤ t) hr₁ hr₂)
    (by norm_num: (0:ℝ)≤4) hn he
  rw [zjM ht hr₂,zero_add] at hd
  exact hd
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zd Finset Real
open scoped Classical
variable {m d n B t r:ℕ} {ε M N:ℝ} {P Q R:Class m}
lemma Dom.scale {f:Ring3 m→ℝ} (hf:Dom B ε t r f M) (hN:0≤ N) :
    Dom B ε t r (fun v => f v*N) (M*N):=by
  refine ⟨fun v => mul_nonneg (hf.nonneg _) hN,mul_nonneg hf.charge hN,?_⟩
  intro S y g K hg hk H
  simpa only [sum_mul,mul_assoc] using mul_le_mul_of_nonneg_right (hf.test S y g K hg hk H) hN
lemma Dom.blank (m B t r:ℕ) (ε:ℝ) (hN:0≤ N) :
    Dom B ε t r (fun _:Ring3 m => 0) N:=by
  refine ⟨fun _ => le_rfl,hN,?_⟩
  intro S y g K _ hk _
  simpa only [mul_zero,sum_const_zero] using mul_nonneg hk hN
structure Track (d B:ℕ) (ε:ℝ) (P:Class m) (M:ℝ):Prop where
  nonneg:0≤ M
  data:∃ (n:ℕ) (p:zb→ℝ) (f:zb→ Ring3 m→ℝ),
    (∀ c v z,P c v z→ c∈ book d n∧ cost d power c v z≤ f c v) ∧
    (∀ c∈ book d n,Dom B ε (width d c) c.sum (f c) (p c)) ∧
    ∑ c∈ book d n,p c≤ M
lemma zfD {e f:zb} (h:e.length= n) :
    (e++f).take n= e∧(e++f).drop n= f:=by
  simp [← h]
lemma Track.unit (d m B:ℕ) (ε:ℝ):Track d B ε (emptyClass m) 1:=by
  refine ⟨zero_le_one,0,fun _ => 1,fun _ _ => 1,?_,?_,by simp [book]⟩
  · rintro _ _ _ ⟨rfl,rfl⟩
    simp [book]
  · intro c hc
    simp only [book,mem_singleton] at hc
    subst c
    simpa using Dom.unit B m ε
lemma Track.append (h:Track d B ε P M) (k:Track d B ε Q N) :
    Track d B ε (cat d P Q) (M*N):=by
  obtain ⟨n,p,f,hp,hf,hM⟩:=h.data
  obtain ⟨l,q,g,hq,hg,hN⟩:=k.data
  let a:=fun c:zb => c.take n
  let b:=fun c:zb => c.drop n
  let r:=fun c => p (a c)*q (b c)
  let y:=fun c v => f (a c) v*g (b c) (post d (a c) v)
  refine ⟨mul_nonneg h.nonneg k.nonneg,n+l,r,y,?_,?_,?_⟩
  · rintro _ v _ ⟨c,e,z,t,rfl,rfl,he,ht⟩
    obtain ⟨hc,hu⟩:=hp _ _ _ he
    obtain ⟨hl,hv⟩:=hq _ _ _ ht
    obtain ⟨hn,hc'⟩:=zB.mp hc
    obtain ⟨hl',he'⟩:=zB.mp hl
    refine ⟨zB.mpr ⟨by rw [List.length_append,hn,hl'],zaN.mpr ⟨hc',he'⟩⟩,?_⟩
    obtain ⟨h₁,h₂⟩:=zfD (f:=e) hn
    unfold y a b
    rw [zfy,h₁,h₂]
    exact mul_le_mul hu hv (zdi ..) ((hf c hc).nonneg v)
  · intro c hc
    have ha:a c∈ book d n:=by
      obtain ⟨he,ht⟩:=zB.mp hc
      exact zB.mpr ⟨by simp [a,he],fun j hj => ht j (List.mem_of_mem_take hj)⟩
    have hb:b c∈ book d l:=by
      obtain ⟨he,ht⟩:=zB.mp hc
      exact zB.mpr ⟨by simp [b,he],fun j hj => ht j (List.mem_of_mem_drop hj)⟩
    have hh:=(hf _ ha).append (hg _ hb)
    have he:a c ++ b c= c:=List.take_append_drop n c
    rw [← zan,← List.sum_append,he] at hh
    exact hh
  · rw [zjp]
    have h₁:0 ≤ ∑ e∈ book d l,q e:=sum_nonneg (fun e he => (hg _ he).charge)
    refine le_trans ?_ (mul_le_mul hM hN h₁ h.nonneg)
    rw [sum_mul]
    apply le_of_eq
    refine sum_congr rfl (fun c hc => ?_)
    rw [mul_sum]
    exact sum_congr rfl fun e _ => by
      obtain ⟨h₁,h₂⟩:=zfD (f:=e) (zB.mp hc).1
      simp only [r,a,b,h₁,h₂]
lemma Track.shifted (h:Track d B ε P M) (t:ℝ) :
    Track d B ε (shift t P) (M*exp (-t)):=by
  obtain ⟨n,p,f,hp,hf,hM⟩:=h.data
  refine ⟨mul_nonneg h.nonneg (exp_pos _).le,n,fun c => p c*exp (-t),
    fun c v => f c v*exp (-t),?_,fun c hc => (hf c hc).scale (exp_pos _).le,?_⟩
  · rintro c v _ ⟨y,hy,rfl⟩
    obtain ⟨hc,he⟩:=hp _ _ _ hy
    rw [zfz]
    exact ⟨hc,mul_le_mul_of_nonneg_right he (exp_pos _).le⟩
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hM (exp_pos _).le
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zd Finset Real
open scoped Classical
variable {m d B:ℕ} {ε a M C:ℝ} {P:Class m}
lemma Bound.byCount (L:Finset zb) (p:zb→ℝ)
    (hN:∀ c∈ L,0≤ p c) (hM : ∑ c∈ L,p c≤ M)
    (hL:∀ c v z,P c v z→ c∈ L)
    (hP:∀ c∈ L,∀ (V:Finset (Ring3 m)) (z:Ring3 m→ℝ) (w:Ring3 m),
      (∀ v∈ V,post d c v= w)→(∀ v∈ V,P c v (z v)) →
      ∑ v∈ V,cost d a c v (z v)≤ p c) :
    Bound d a P M:=by
  refine ⟨(sum_nonneg hN).trans hM,?_⟩
  intro ι S c v z w hi hw hp
  rw [← sum_fiberwise_of_maps_to (fun i hh => hL _ _ _ (hp i hh))]
  refine le_trans (sum_le_sum fun e he => ?_) hM
  let T:=S.filter (fun i => c i= e)
  have hj:Set.InjOn v ↑T:=by
    intro i h₁ j h₂ ht
    obtain ⟨h₃,h₄⟩:=mem_filter.mp h₁
    obtain ⟨h₅,h₆⟩:=mem_filter.mp h₂
    exact hi h₃ h₅ (Prod.ext (h₄.trans h₆.symm) ht)
  by_cases hT:T.Nonempty
  case neg =>
    change ∑ i∈ T,_≤_
    rw [not_nonempty_iff_eq_empty.mp hT,sum_empty]
    exact hN _ he
  have:Nonempty ι:=⟨hT.choose⟩
  choose! u hu using fun b hb => mem_image.mp (show b∈ T.image v from hb)
  let f:=fun b => z (u b)
  have hf (i:ι) (hh:i∈ T):f (v i)= z i :=
    congrArg z (hj (hu _ (mem_image_of_mem v hh)).1 hh (hu _ (mem_image_of_mem v hh)).2)
  have hw' (b:Ring3 m) (hb:b∈ T.image v):post d e b= w:=by
    obtain ⟨i,hh,rfl⟩:=mem_image.mp hb
    obtain ⟨hi',rfl⟩:=mem_filter.mp hh
    exact hw i hi'
  have hp' (b:Ring3 m) (hb:b∈ T.image v):P e b (f b):=by
    obtain ⟨i,hh,rfl⟩:=mem_image.mp hb
    rw [hf i hh,← (mem_filter.mp hh).2]
    exact hp i (mem_filter.mp hh).1
  have he':=hP e he (T.image v) f w hw' hp'
  rw [sum_image hj] at he'
  refine le_trans (le_of_eq (sum_congr rfl (fun i hh => ?_))) he'
  rw [hf i hh,(mem_filter.mp hh).2]
def guarded (P:Class m):Class m:=fun c v z => P c v z∧ c.sum≤ m
def CollisionRate (B:ℕ) (ε C:ℝ):Prop :=
  ∀ s,Good B s→ energy (pack s)≤ rate ε s+C
lemma Track.bound (h:Track d B ε P M) (hc:CollisionRate B ε C) :
    Bound d power (guarded P) (exp C*M):=by
  obtain ⟨n,p,f,hp,hf,hM⟩:=h.data
  refine Bound.byCount (book d n) (fun c => exp C*p c)
    (fun c hh => mul_nonneg (exp_pos C).le (hf _ hh).charge) ?_
    (fun c v z he => (hp _ _ _ he.1).1) ?_
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hM (exp_pos _).le
  · intro c hh V z w hw hP
    by_cases hV:V.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hV,sum_empty]
      exact mul_nonneg (exp_pos C).le (hf _ hh).charge
    obtain ⟨v,hv⟩:=hV
    exact (sum_le_sum (fun x hx => (hp _ _ _ (hP x hx).1).2)).trans
      ((hf _ hh).bound (hP _ hv).2 hc V (w:=w) hw)
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zd Finset Real
open scoped Classical
inductive Blend (d B:ℕ) (ε:ℝ) {m:ℕ}:Class m→ℝ→ Prop
  | track {P M} (h:Track d B ε P M):Blend d B ε P M
  | cuts {κ:Type} {F:κ→ Class m} {p:κ→ℝ} {P M}
      (hM:0≤ M) (h:∀ k,Blend d B ε (F k) (p k))
      (hp:∀ S:Finset κ,∑ k∈ S,p k≤ M)
      (he:∀ c v z,P c v z→∃ k y,F k c v y∧ y≤ z):Blend d B ε P M
variable {m d B:ℕ} {ε M N C:ℝ} {P Q R:Class m}
lemma Blend.nonneg (h:Blend d B ε P M):0≤ M:=by
  cases h with
  | track hh => exact hh.nonneg
  | cuts hm => exact hm
lemma Blend.restrict (h:Blend d B ε P M) (hM:M≤ N)
    (he:∀ c v z,Q c v z→∃ y,P c v y∧ y≤ z) :
    Blend d B ε Q N:=by
  refine Blend.cuts (h.nonneg.trans hM) (fun _:Unit => h) ?_ ?_
  · intro S
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (f:=fun _ => M) (fun _ _ _ => h.nonneg)) (by simpa using hM)
  exact fun c v z hh => ⟨(),he _ _ _ hh⟩
lemma Blend.append (h:Blend d B ε P M) (k:Blend d B ε Q N) :
    Blend d B ε (cat d P Q) (M*N):=by
  induction h with
  | track hh =>
    induction k with
    | track kk => exact Blend.track (hh.append kk)
    | cuts hn _ hp he ih =>
      refine Blend.cuts (mul_nonneg hh.nonneg hn) ih ?_ ?_
      · intro S
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hp S) hh.nonneg
      · rintro _ v _ ⟨e,f,x,t,rfl,rfl,hx,ht⟩
        obtain ⟨i,y,hk,hy⟩:=he _ _ _ ht
        exact ⟨i,x+y,⟨e,f,x,y,rfl,rfl,hx,hk⟩,add_le_add le_rfl hy⟩
  | cuts hm _ hp he ih =>
    refine Blend.cuts (mul_nonneg hm k.nonneg) ih ?_ ?_
    · intro S
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hp S) k.nonneg
    · rintro _ v _ ⟨e,f,x,t,rfl,rfl,hx,ht⟩
      obtain ⟨i,y,hk,hy⟩:=he _ _ _ hx
      exact ⟨i,y+t,⟨e,f,y,t,rfl,rfl,hk,ht⟩,add_le_add hy le_rfl⟩
lemma Blend.bound (h:Blend d B ε P M) (hc:CollisionRate B ε C) :
    Bound d power (guarded P) (exp C*M):=by
  induction h with
  | track hh => exact hh.bound hc
  | @cuts κ F p P M hm _ hp he ih =>
    let Q:Class m:=fun c v z => ∃ k,guarded (F k) c v z
    have hq:Bound d power Q (exp C*M):=by
      refine Bound.byPieces (mul_nonneg (exp_pos _).le hm) ih ?_ (fun _ _ _ hx => hx)
      intro S
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hp S) (exp_pos _).le
    apply hq.include zaI.le
    intro c v z h
    obtain ⟨k,y,hk,hy⟩:=he _ _ _ h.1
    exact ⟨y,⟨k,hk,h.2⟩,hy⟩
lemma Blend.starBound (h:Blend d B ε P (1/2)) :
    Blend d B ε (star d P) 2:=by
  have hb (n:ℕ):Blend d B ε (times d P n) ((1/2)^n):=by
    induction n with
    | zero => rw [times,pow_zero]; exact Blend.track (Track.unit ..)
    | succ n ih => rw [times,pow_succ']; exact h.append ih
  refine Blend.cuts (by norm_num) hb ?_ (fun _ _ z ⟨n,hn⟩ => ⟨n,z,hn,le_rfl⟩)
  apply zcB (fun i => by positivity)
  intro n
  rw [geom_sum_eq (by norm_num: (1:ℝ)/2≠1),div_le_iff_of_neg (by norm_num)]
  linarith only [show (0:ℝ)≤(1/2)^n by positivity]
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zd za.zf Finset Real
open scoped Classical
variable {m d n H B t:ℕ} {ε M:ℝ} {P:Class m}
lemma Track.void (d B:ℕ) (ε:ℝ) (hm:0≤ M)
    (h:∀ c v z,¬P c v z):Track d B ε P M:=by
  refine ⟨hm,0,fun _ => 0,fun _ _ => 0,?_,?_,by simpa using hm⟩
  · exact fun c v z he => (h _ _ _ he).elim
  · exact fun _ _ => Dom.blank _ _ _ _ _ le_rfl
def overhead (d H:ℕ):ℝ:=10+d+H
def media (t:ℕ):ℝ:=10+log (1+(t:ℝ))
lemma zoc (d H:ℕ) :
    (1+exp (d*log 2+H))*exp 1≤ exp (overhead d H-4):=by
  have hl:log 2≤1:=by linarith only [log_le_sub_one_of_pos (by norm_num: (0:ℝ)<2)]
  have h₁:1≤ exp (d*log 2+H):=one_le_exp_iff.mpr
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))) (Nat.cast_nonneg _))
  calc
    _≤ exp 1*exp (d*log 2+H)*exp 1:=by
      have h₂:=mul_le_mul_of_nonneg_right (add_one_le_exp 1) (exp_pos (d*log 2+H)).le
      exact mul_le_mul_of_nonneg_right (by linarith only [h₁,h₂]) (exp_pos _).le
    _≤_:=by
      rw [← exp_add,← exp_add,exp_le_exp,overhead]
      linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg d)]
lemma znr (hε:ε≤1) (t:ℕ) :
    4*exp (rowPrice ε t)≤ exp (media t-4):=by
  have hn:0≤ log (1+(t:ℝ)):=log_nonneg (by simp)
  have hh:=mul_le_mul_of_nonneg_right hε (show 0≤1+log (1+(t:ℝ)) by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right
    (show (4:ℝ)≤ exp 3 by linarith only [add_one_le_exp 3]) (exp_pos _).le) ?_
  rw [← exp_add,exp_le_exp,media,rowPrice]
  linarith only [hh]
def free (m d H B t:ℕ):Class m:=fun c _ z =>
  fits d c∧ width d c= t∧0< t∧ t≤ B∧ z= zad H t c.sum
def zt (m d t:ℕ):Class m:=fun c v z =>
  fits d c∧ width d c= t∧ OpenRun d t v∧8*(d+4)≤ t ∧
    t≤8*c.sum∧2*c.sum≤ t∧ z=0
lemma zcV {c:zb} (hd:0< d) (hc:fits d c) (ht:width d c= t) :
    c∈ book d (t/d):=zB.mpr ⟨by rw [← ht,width,Nat.mul_div_cancel _ hd],hc⟩
lemma zgi (hd:0< d) (hd':log (d+1:ℝ)≤ slope*d)
    (hε:∀ t≤ B,rowPrice ε t≤1) (m H t:ℕ) :
    Track d B ε (free m d H B t) (exp (overhead d H-4)):=by
  by_cases ht:0< t∧ t≤ B∧ d∣ t
  case neg =>
    apply Track.void _ _ _ (exp_pos _).le
    rintro c v z ⟨_,he,hh,hb,_⟩
    exact ht ⟨hh,hb,he ▸ dvd_mul_left d c.length⟩
  have he (c:zb) (hc:c∈ book d (t/d)):width d c= t:=by
    rw [zX hc,Nat.div_mul_cancel ht.2.2]
  let y:=fun c:zb => pay d c*exp (-zad H t c.sum)
  let p:=fun c => exp (zbn d power c+rowPrice ε (width d c))*y c
  let f:=fun c (v:Ring3 m) => (ze d c v)^power*y c
  refine ⟨(exp_pos _).le,t/d,p,f,?_,?_,?_⟩
  · rintro c v z ⟨hc,hw,_,_,rfl⟩
    refine ⟨zcV hd hc hw,le_of_eq ?_⟩
    unfold cost f y
    ring
  · intro c hc
    exact (extracted (zay hc) (by rw [he _ hc]; exact ht.1)
      (by rw [he _ hc]; exact ht.2.1) zaI (by norm_num [power]) ε m).scale
        (mul_nonneg (zp ..) (exp_pos _).le)
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_right (zpp hd' H (t/d))
      (exp_pos 1).le).trans (zoc ..))
    rw [sum_mul]
    refine sum_le_sum fun c hc => ?_
    calc
      p c= rawPrice d H c*exp (rowPrice ε t):=by
        simp only [p,y,rawPrice,he _ hc,sub_eq_add_neg,exp_add]
        ring
      _≤_:=mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hε _ ht.2.1)) (zpo ..)
lemma zko (hd:0< d) (hB:d+4≤ B)
    (hε:ε≤1) (m t:ℕ) :
    Track d B ε (zt m d t) (exp (media t-4)):=by
  let good:=fun c => width d c= t∧8*(d+4)≤ t∧ t≤8*c.sum∧2*c.sum≤ t
  let f:=fun c (v:Ring3 m) => if good c then gate d t v*pay d c else 0
  let p:=fun c => 4*exp (rowPrice ε t)*pay d c
  refine ⟨(exp_pos _).le,t/d,p,f,?_,?_,?_⟩
  · rintro c v _ ⟨hc,hw,hr,ht,h₁,h₂,rfl⟩
    refine ⟨zcV hd hc hw,?_⟩
    simp only [f,if_pos (show good c from ⟨hw,ht,h₁,h₂⟩),gate,if_pos hr,one_mul]
    simpa using zcc d c v le_rfl zaI.le (z:=0) le_rfl
  · intro c hc
    by_cases hh:good c
    · obtain ⟨hw,ht,h₁,h₂⟩:=hh
      simp only [f,if_pos (show good c from ⟨hw,ht,h₁,h₂⟩),hw]
      exact (zlK hB ht h₁ h₂ m ε).scale (zp ..)
    · simp only [f,if_neg hh]
      exact Dom.blank _ _ _ _ _ (mul_nonneg (by positivity) (zp ..))
  · unfold p
    rw [← mul_sum,zbh,mul_one]
    exact znr hε t
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zd za.zf Finset Real
open scoped Classical
variable {m d B H:ℕ} {ε M N:ℝ} {P Q R:Class m}
lemma Blend.union (hp:Blend d B ε P M) (hq:Blend d B ε Q N)
    (he:∀ c v z,R c v z→ P c v z∨ Q c v z) :
    Blend d B ε R (M+N):=by
  let F:Bool→ Class m:=fun i => if i then P else Q
  let f:=fun i:Bool => if i then M else N
  have h (i:Bool):Blend d B ε (F i) (f i):=by
    cases i
    · exact hq
    · exact hp
  refine Blend.cuts (add_nonneg hp.nonneg hq.nonneg) h ?_ ?_
  · intro S
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun i _ _ => (h i).nonneg)) (by simp [f])
  · intro c v z hh
    rcases he c v z hh with e | e
    · exact ⟨true,z,e,le_rfl⟩
    · exact ⟨false,z,e,le_rfl⟩
lemma Blend.labels {F:ℕ→ Class m} {g:ℕ→ℝ}
    (hb:∀ n,Track d B ε (F n) (exp (g n-4)))
    (hsplit:∀ c v z,P c v z→∃ n y,F n c v y∧ y+(g n+label n)≤ z) :
    Blend d B ε P (1/8):=by
  refine Blend.cuts (by norm_num)
    (fun n => Blend.track ((hb n).shifted (g n+label n))) ?_ hsplit'
  intro S
  have hh (n:ℕ):exp (g n-4)*exp (-(g n+label n))= exp (-4)*exp (-label n):=by
    rw [← exp_add,← exp_add]; ring_nf
  simp_rw [hh,← mul_sum]
  exact (mul_le_mul zab (zdA S) (sum_nonneg (fun _ _ => (exp_pos _).le))
    (by norm_num)).trans (by norm_num)
where
  hsplit':∀ c v z,P c v z→∃ n y,shift (g n+label n) (F n) c v y∧ y≤ z:=by
    intro c v z hh
    obtain ⟨n,y,hy,hz⟩:=hsplit _ _ _ hh
    exact ⟨n,_,⟨y,hy,rfl⟩,hz⟩
def smallFee (d H B t:ℕ):=overhead d H+if t= B then 0 else label t
def mediumFee (t:ℕ):=media t+label t
def tile (m d H B:ℕ):Class m:=fun c v z =>
  (∃ t,shift (smallFee d H B t) (free m d H B t) c v z) ∨
  (∃ t,shift (mediumFee t) (zt m d t) c v z)
lemma zri (hd:0< d) (hd':log (d+1:ℝ)≤ slope*d)
    (hb:d+4≤ B) (hε:∀ t≤ B,rowPrice ε t≤1) (he:ε≤1) (m H:ℕ) :
    Blend d B ε (tile m d H B) (1/2):=by
  let full:=shift (overhead d H) (free m d H B B)
  let tail:Class m:=fun c v z =>
    ∃ t,shift (overhead d H+label t) (free m d H B t) c v z
  let medium:Class m:=fun c v z =>
    ∃ t,shift (mediumFee t) (zt m d t) c v z
  have h₁:Blend d B ε full (1/16):=by
    have h:=Blend.track ((zgi hd hd' hε m H B).shifted (overhead d H))
    refine h.restrict ?_ (fun _ _ z hh => ⟨z,hh,le_rfl⟩)
    rw [← exp_add,show overhead d H-4 + -overhead d H = -4 by ring]
    exact zab
  have h₂:Blend d B ε tail (1/8):=by
    apply Blend.labels (g:=fun _ => overhead d H) (zgi hd hd' hε m H)
    rintro c v z ⟨t,y,hh,hz⟩
    exact ⟨t,y,hh,hz.ge⟩
  have h₃:Blend d B ε medium (1/8):=by
    apply Blend.labels (g:=media) (zko hd hb he m)
    rintro c v z ⟨t,y,hh,hz⟩
    exact ⟨t,y,hh,hz.ge⟩
  let both:Class m:=fun c v z => tail c v z∨ medium c v z
  have h:Blend d B ε both (1/8+1/8):=h₂.union h₃ (fun _ _ _ h => h)
  apply (h₁.union h (R:=tile m d H B) ?_).restrict (by norm_num)
    (fun _ _ z hh => ⟨z,hh,le_rfl⟩)
  rintro c v z (⟨t,ht⟩|ht)
  · by_cases hh:t= B
    · left
      subst t
      simpa [smallFee,full] using ht
    · exact Or.inr (Or.inl ⟨t,by simpa only [smallFee,if_neg hh] using ht⟩)
  · exact Or.inr (Or.inr ht)
def strip (m d H B:ℕ):=guarded (star d (tile m d H B))
lemma zqR (hd:0< d) (hd':log (d+1:ℝ)≤ slope*d)
    (hb:d+4≤ B) :
    ∃ K:ℝ,1≤ K∧∀ m H,Bound d power (strip m d H B) K:=by
  let ε:ℝ:=1/(1+B)
  have hε:0<ε:=by unfold ε; positivity
  have he:ε≤1:=(div_le_one (by positivity:0<(1:ℝ)+B)).mpr (by simp)
  have hf (t:ℕ) (ht:t≤ B):rowPrice ε t≤1:=by
    rw [rowPrice,show ε=1/(1+(B:ℝ)) from rfl,div_mul_eq_mul_div,one_mul,div_le_one (by positivity)]
    linarith only [log_le_sub_one_of_pos (by positivity:0<1+(t:ℝ)),
      show (t:ℝ)≤ B by exact_mod_cast ht]
  obtain ⟨C,hc,h⟩:=zjP B hε
  refine ⟨exp C*2,by linarith only [one_le_exp_iff.mpr hc],?_⟩
  exact fun m H => (zri hd hd' hb hf he m H).starBound.bound h
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zd za.Prefix Finset Real
open scoped Classical
variable {m d t r:ℕ} {v w:Ring3 m}
def spread (d t r:ℕ):ℝ:=(2:ℝ)^d*3^r/2^t
lemma zbl (d t r:ℕ):0< spread d t r:=by unfold spread; positivity
lemma mesh (ht:d≤ t) (hv: (2:ℤ)^(t-d)∣ v.valMinAbs) (r:ℕ) :
    ∃ k:ℤ,spread d t r*zk v= zg d (advance t r v)+k:=by
  obtain ⟨a,ha⟩:=hv
  let b:=(advance t r v).valMinAbs
  have hd: ((3^m:ℕ):ℤ)∣(3:ℤ)^r*a-2^d*b:=by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [show (b:Ring3 m)= advance t r v from ZMod.coe_valMinAbs _,
      zex ht ha,sub_self]
  obtain ⟨c,hc⟩:=hd
  have hf: (3:ℝ)^r*a-2^d*(b:ℝ)=3^m*c:=by exact_mod_cast hc
  have hp: (2:ℝ)^d*v.valMinAbs=2^t*(a:ℝ):=by
    rw [ha]
    push_cast
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le ht]
  refine ⟨c,?_⟩
  unfold spread zg zk
  change (2:ℝ)^d*3^r/2^t*((v.valMinAbs:ℝ)/3^m) =
    2^d*((b:ℝ)/3^m)+(c:ℝ)
  field_simp
  linear_combination (3:ℝ)^r*hp+(2:ℝ)^t*hf
lemma zml (I:Finset ℤ) {x s:ℝ} (hs:0≤ s)
    (hi:∀ k∈ I,|x+k| ≤ s/2) :
    (I.card:ℝ)≤1+s:=by
  by_cases h:I.Nonempty
  case neg => simp only [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]; positivity
  let a:=I.min' h
  let b:=I.max' h
  have ha:=(abs_le.mp (hi a (I.min'_mem h))).1
  have hb:=(abs_le.mp (hi b (I.max'_mem h))).2
  have he:I ⊆ Icc a b:=fun i hh => mem_Icc.mpr ⟨I.min'_le _ hh,I.le_max' _ hh⟩
  have ht:a≤ b:=I.min'_le b (I.max'_mem h)
  have hh:=card_le_card he
  rw [Int.card_Icc] at hh
  have hz: (I.card:ℤ)≤ b+1-a:=by omega
  have hy: (I.card:ℝ)≤ b+1-a:=by exact_mod_cast hz
  linarith only [ha,hb,hy]
lemma zdN (V:Finset (Ring3 m)) {x s:ℝ} (hs:0< s)
    (hv:∀ v∈ V,∃ k:ℤ,s*zk v= x+k) :
    (V.card:ℝ)≤1+s:=by
  choose! f hf using hv
  have hi:Set.InjOn f ↑V:=by
    intro u hu v hh he
    exact zbw _ (mul_left_cancel₀ hs.ne'
      (by rw [hf u hu,hf v hh,he]))
  rw [← card_image_of_injOn hi]
  apply zml _ (x:=x) hs.le
  intro k hk
  obtain ⟨v,he,rfl⟩:=mem_image.mp hk
  rw [← hf v he,abs_mul,abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_left (zba _) hs.le).trans_eq (by ring)
lemma branches (V:Finset (Ring3 m)) (hh:∀ v∈ V,OpenRun d t v)
    (hw:∀ v∈ V,advance t r v= w): (V.card:ℝ)≤1+spread d t r:=by
  apply zdN V (x:=zg d w) (zbl ..)
  intro v hv
  rw [← hw v hv]
  exact mesh (hh v hv).pos (hh v hv).divides _
lemma zmF (V:Finset (Ring3 m)) (hh:∀ v∈ V,OpenRun d t v)
    (hw:∀ v∈ V,advance t r v=0): (V.card:ℝ)≤ spread d t r:=by
  have hp: (0:Ring3 m) ∉ V:=fun hv => (hh 0 hv).nonzero rfl
  have he (v) (hv:v∈ insert 0 V) :
      ∃ k:ℤ,spread d t r*zk v= zg d (0:Ring3 m)+k:=by
    rcases mem_insert.mp hv with rfl | hv
    · exact ⟨0,by simp [zbY,zg]⟩
    rw [← hw v hv]
    exact mesh (hh v hv).pos (hh v hv).divides _
  have h:=zdN _ (zbl ..) he
  rw [card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one] at h
  linarith only [h]
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zd Finset Real
open scoped Classical
variable {m d n t:ℕ} {a M:ℝ} {P:Class m}
def stretch:ℝ:=(ordQ+ordP*3)/2
lemma zbQ:0< stretch:=by unfold stretch; have:=zbf; have:=zy; positivity
lemma zcP:stretch≤3/4:=by unfold stretch; linarith [zaG,zdS]
def runPay (d t:ℕ) (c:zb):=pay d c*(1+spread d t c.sum)
def zeroPay (d t:ℕ) (c:zb):=pay d c*spread d t c.sum
lemma zeN (d t:ℕ) (c:zb):0≤ zeroPay d t c :=
  mul_nonneg (zp ..) (zbl ..).le
lemma zcL (d t:ℕ) (c:zb):runPay d t c= pay d c+zeroPay d t c:=by
  simp only [runPay,zeroPay,mul_add,mul_one]
lemma zpT (d t:ℕ) (c:zb):0≤ runPay d t c:=by
  rw [zcL]
  exact add_nonneg (zp ..) (zeN ..)
lemma zeO (d n:ℕ) :
    ∑ c∈ book d n,zeroPay d (n*d) c=(2:ℝ)^d*stretch^(n*d):=by
  calc
    _=(∑ c∈ book d n,pay d c*(3:ℝ)^c.sum)*(2^d/2^(n*d)):=by
      rw [sum_mul]
      exact sum_congr rfl fun c _ => by unfold zeroPay spread; ring
    _=_:=by rw [zdY,stretch,div_pow]; ring
lemma zhz (d n:ℕ) :
    ∑ c∈ book d n,runPay d (n*d) c=1+(2:ℝ)^d*stretch^(n*d):=by
  simp only [zcL,sum_add_distrib,zbh,zeO]
lemma zdq {c:zb} (V:Finset (Ring3 m)) (z:Ring3 m→ℝ)
    {x b:ℝ} (hc: (V.card:ℝ)≤ b) (hz:∀ v∈ V,x≤ z v) :
    ∑ v∈ V,cost d 0 c v (z v)≤(pay d c*b)*exp (-x):=by
  refine le_trans (sum_le_sum fun v hv => zcc d c v le_rfl le_rfl (hz v hv)) ?_
  simp only [zdj,sum_const,nsmul_eq_mul]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (zp ..)) (exp_pos _).le)
lemma Bound.ofRuns (n:ℕ) (x:ℝ) (L:Finset zb)
    (hP:∀ c v z,P c v z→ c∈ L∧ width d c= n*d∧ OpenRun d (n*d) v∧ x≤ z)
    (hM: (∑ c∈ L,runPay d (n*d) c)*exp (-x)≤ M) :
    Bound d 0 P M:=by
  refine Bound.byCount L (fun c => runPay d (n*d) c*exp (-x))
    (fun _ _ => mul_nonneg (zpT ..) (exp_pos _).le)
    (by rw [← sum_mul]; exact hM) (fun _ _ _ h => (hP _ _ _ h).1) ?_
  intro c _ V z w hw hp
  refine zdq V z (branches V (fun v hv => (hP _ _ _ (hp v hv)).2.2.1) (w:=w) ?_)
    (fun v hv => (hP _ _ _ (hp v hv)).2.2.2)
  intro v hv
  rw [← (hP _ _ _ (hp v hv)).2.1]
  exact hw v hv
lemma Bound.ofTerminal (n:ℕ) (x:ℝ)
    (hP:∀ c v z,P c v z→ c∈ book d n∧ OpenRun d (n*d) v ∧
      post d c v=0∧ x≤ z)
    (hM: (2:ℝ)^d*stretch^(n*d)*exp (-x)≤ M) :
    Bound d 0 P M:=by
  refine Bound.byCount (book d n) (fun c => zeroPay d (n*d) c*exp (-x))
    (fun _ _ => mul_nonneg (zeN ..) (exp_pos _).le)
    (by rw [← sum_mul,zeO]; exact hM) (fun _ _ _ h => (hP _ _ _ h).1) ?_
  intro c hc V z w _ hp
  refine zdq V z (zmF V (fun v hv => (hP _ _ _ (hp v hv)).2.1) ?_)
    (fun v hv => (hP _ _ _ (hp v hv)).2.2.2)
  intro v hv
  rw [← zX hc]
  exact (hP _ _ _ (hp v hv)).2.2.1
def lengthClass (P:Class m) (n:ℕ):Class m :=
  fun c v z => P c v z∧ c.length= n
lemma Bound.lengths {p:ℕ→ℝ} (hM:0≤ M)
    (hb:∀ n,Bound d a (lengthClass P n) (p n))
    (hs:∀ S:Finset ℕ,∑ n∈ S,p n≤ M):Bound d a P M :=
  Bound.byPieces hM hb hs (fun c _ _ h => ⟨c.length,h,rfl⟩)
lemma Bound.void (d:ℕ) (a:ℝ) (hm:0≤ M) (h:∀ c v z,¬P c v z) :
    Bound d a P M:=by
  refine ⟨hm,?_⟩
  intro ι S c v z w _ _ hp
  have hh:S = ∅ :=eq_empty_iff_forall_notMem.mpr (fun i hi => h _ _ _ (hp i hi))
  rw [hh,sum_empty]
  exact hm
end za.Raw
end
noncomputable section
namespace za.Raw
open Finset Real
open scoped Classical
variable {d n t r:ℕ}
def off (t r:ℕ):Prop:=t>8*r∨ t<2*r
lemma znU (h:8*r≤ t):1≤(1/2:ℝ)^r*(1091/1000)^t:=by
  have he: (2:ℝ)^r≤(1091/1000)^t:=by
    calc
      _≤((1091/1000:ℝ)^8)^r:=pow_le_pow_left₀ (by norm_num) (by norm_num) r
      _≤_:=by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) h
  rw [div_pow,one_pow,one_div,inv_mul_eq_div]
  exact (one_le_div (by positivity)).mpr he
lemma znV (h:t≤2*r):1≤(2:ℝ)^r*(3/4)^t:=by
  have he: (4/3:ℝ)^t≤2^r:=by
    calc
      _≤(4/3:ℝ)^(2*r):=pow_le_pow_right₀ (by norm_num) h
      _≤_:=by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) r
  rw [show (3/4:ℝ)=(4/3)⁻¹ by norm_num,inv_pow,← div_eq_mul_inv]
  exact (one_le_div (by positivity)).mpr he
lemma tilted (d n:ℕ) (x y:ℝ) :
    (∑ c∈ book d n,pay d c*(x^c.sum*y^(n*d)))=((ordQ+ordP*x)*y)^(n*d):=by
  simp only [← mul_assoc,← sum_mul,zdY,mul_pow]
def atypical (d n:ℕ):=(book d n).filter (fun c => off (n*d) c.sum)
lemma ziN (d n:ℕ) :
    ∑ c∈ atypical d n,pay d c≤2*(49/50:ℝ)^(n*d):=by
  let g:=fun c:zb => pay d c*((1/2:ℝ)^c.sum*(1091/1000)^(n*d))
  let h:=fun c:zb => pay d c*((2:ℝ)^c.sum*(3/4)^(n*d))
  have hg (c):0≤ g c:=mul_nonneg (zp ..) (by positivity)
  have hh (c):0≤ h c:=mul_nonneg (zp ..) (by positivity)
  have he (c) (hc:c∈ atypical d n):pay d c≤ g c+h c:=by
    rcases (mem_filter.mp hc).2 with H|H
    · exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (zp ..)
        (znU H.le)) (hh _)
    · exact le_add_of_nonneg_of_le (hg _) (le_mul_of_one_le_right (zp ..)
        (znV H.le))
  refine (sum_le_sum he).trans ((sum_le_sum_of_subset_of_nonneg
    (show atypical d n ⊆ book d n from filter_subset _ _)
    (fun c _ _ => add_nonneg (hg c) (hh c))).trans ?_)
  unfold g h
  rw [sum_add_distrib,tilted,tilted,two_mul]
  have:=zy
  have:=zbf
  exact add_le_add (pow_le_pow_left₀ (by positivity) (by linarith [zaG,zbg.2]) _)
    (pow_le_pow_left₀ (by positivity) (by linarith [zaG,zdS]) _)
lemma zhT (ht:8*d≤ t): (2:ℝ)^d*stretch^t≤(49/50)^t:=by
  have h: (2:ℝ)^d≤(7/6)^t:=by
    calc
      _≤((7/6:ℝ)^8)^d:=pow_le_pow_left₀ (by norm_num) (by norm_num) d
      _≤_:=by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) ht
  refine (mul_le_mul h (pow_le_pow_left₀ zbQ.le zcP t) (pow_nonneg zbQ.le _) (by positivity)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
lemma zpU (ht:8*d≤ n*d) :
    ∑ c∈ book d n,runPay d (n*d) c≤2:=by
  rw [zhz]
  linarith only [(zhT ht).trans
    (pow_le_one₀ (by norm_num: (0:ℝ)≤49/50) (by norm_num))]
lemma ziO (ht:8*d≤ n*d) :
    ∑ c∈ atypical d n,runPay d (n*d) c≤3*(49/50:ℝ)^(n*d):=by
  simp only [zcL,sum_add_distrib]
  have he : ∑ c∈ atypical d n,zeroPay d (n*d) c≤(49/50:ℝ)^(n*d) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => zeN ..)).trans
      ((zeO ..).trans_le (zhT ht))
  linarith only [he,ziN d n]
lemma decay (t:ℕ) :
    (49/50:ℝ)^t*exp ((t:ℝ)/128)≤ exp (-(t:ℝ)/100):=by
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_pow,log_exp]
  linarith only [mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num: (0:ℝ)<49/50)) (Nat.cast_nonneg t),
    Nat.cast_nonneg (α:=ℝ) t]
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zf za.zd Finset Real
open scoped Classical
variable {m d n:ℕ}
lemma zdx (S:Finset ℕ) : ∑ n∈ S,(1/2:ℝ)^n≤2:=by
  apply zcB (fun i => by positivity) _ S
  intro n
  rw [geom_sum_eq (by norm_num: (1:ℝ)/2≠1),div_le_iff_of_neg (by norm_num)]
  linarith only [show (0:ℝ)≤(1/2)^n by positivity]
lemma decade (hd:1024≤ d) (hn:1≤ n) :
    (49/50:ℝ)^(n*d)*exp (((n*d:ℕ):ℝ)/128)≤(1/256)*(1/2)^n:=by
  have ht: (1024:ℝ)*n≤((n*d:ℕ):ℝ):=by
    exact_mod_cast (show 1024*n≤ n*d by rw [Nat.mul_comm 1024]; exact Nat.mul_le_mul_left _ hd)
  have hn': (1:ℝ)≤ n:=by exact_mod_cast hn
  have h₂:exp (-1)≤1/2:=by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  refine (decay _).trans ?_
  calc
    _≤ exp (-4)*exp (-4)*exp (-1)^n:=by
      rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
      linarith only [ht,hn']
    _≤_:=mul_le_mul ((mul_le_mul zab zab (exp_pos _).le
      (by norm_num)).trans (by norm_num)) (pow_le_pow_left₀ (exp_pos _).le h₂ _)
        (by positivity) (by norm_num)
def zam (m d:ℕ):Class m:=fun c v z =>
  fits d c∧ OpenRun d (width d c) v∧ post d c v=0 ∧
   -(width d c:ℝ)/128≤ z
def aberrant (m d:ℕ):Class m:=fun c v z =>
  fits d c∧ OpenRun d (width d c) v∧8*d≤ width d c ∧
   off (width d c) c.sum ∧ -(width d c:ℝ)/128≤ z
lemma zic (hd:1024≤ d) (m:ℕ) :
    Bound d 0 (zam m d) ((2:ℝ)^d):=by
  let p:=fun n:ℕ => (2:ℝ)^d*(1/256)*(1/2)^n
  refine Bound.lengths (by positivity) (p:=p) ?_ ?_
  · intro n
    by_cases hn:n=0
    · subst n
      apply Bound.void _ _ (by unfold p; positivity)
      rintro c v _ ⟨⟨_,ho,_⟩,hc⟩
      have hh:=ho.pos
      rw [width,hc] at hh
      omega
    apply Bound.ofTerminal n (-((n*d:ℕ):ℝ)/128)
    · rintro c v z ⟨⟨hf,ho,hw,hz⟩,hc⟩
      rw [width,hc] at ho hz
      exact ⟨zB.mpr ⟨hc,hf⟩,ho,hw,hz⟩
    · unfold p
      rw [neg_div,neg_neg,mul_assoc,mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ zbQ.le (show stretch≤49/50 by linarith [zcP]) _)
        (exp_pos _).le).trans (decade hd (by omega))
  · intro S
    unfold p
    rw [← mul_sum,mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (by linarith only [zdx S])
lemma zis (hd:1024≤ d) (m:ℕ) :
    Bound d 0 (aberrant m d) (1/16):=by
  let p:=fun n:ℕ => (3:ℝ)*(1/256)*(1/2)^n
  refine Bound.lengths (by norm_num) (p:=p) ?_ ?_
  · intro n
    by_cases ht:8*d≤ n*d
    case neg =>
      apply Bound.void _ _ (by unfold p; positivity)
      rintro c v _ ⟨⟨_,_,hh,_⟩,hc⟩
      exact ht (by simpa only [width,hc] using hh)
    have hn:1≤ n:=by by_contra! he; rw [show n=0 by omega] at ht; omega
    apply Bound.ofRuns n (-((n*d:ℕ):ℝ)/128) (atypical d n)
    · rintro c v z ⟨⟨hf,ho,_,hh,hz⟩,hc⟩
      rw [width,hc] at ho hh hz
      exact ⟨mem_filter.mpr ⟨zB.mpr ⟨hc,hf⟩,hh⟩,by rw [width,hc],ho,hz⟩
    · unfold p
      refine (mul_le_mul_of_nonneg_right (ziO ht) (exp_pos _).le).trans ?_
      rw [neg_div,neg_neg,mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left (decade hd hn) (by norm_num)
  · intro S
    unfold p
    rw [← mul_sum]
    linarith only [zdx S]
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zw Finset Real
open scoped Classical
def mixed (d:ℕ) (c:zb):Prop:=∀ j∈ c,0< j∧ j< d
def pureBook (d n:ℕ):=(book d n).filter (fun c => ¬mixed d c)
def badTilt (d:ℕ) (x:ℝ) (c:zb):=if mixed d c then 0 else pay d c*x^c.sum
def rowTilt (d:ℕ) (x:ℝ) (j:ℕ):=rowMass d j*x^j
def badHead (d:ℕ) (x:ℝ) (j:ℕ):=if 0< j∧ j< d then 0 else rowTilt d x j
variable {d n:ℕ} {x:ℝ}
lemma zbL (d:ℕ) (hx:0≤ x) (j:ℕ):0≤ rowTilt d x j :=
  mul_nonneg (zcK ..) (pow_nonneg hx _)
lemma ziT (d:ℕ) (hx:0≤ x) (hy:x≤3) :
    ∑ j∈ range (d+1),badHead d x j≤2*ordQ^d:=by
  have:=zy
  have ht:rowTilt d x d≤ ordQ^d:=by
    simp only [rowTilt,rowMass,Nat.choose_self,Nat.cast_one,one_mul,mul_assoc]
    rw [← mul_pow]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) (by nlinarith [zdT]))
  have hz:rowTilt d x 0= ordQ^d:=by simp [rowTilt,rowMass]
  have hh (j) (hj:j∈ range (d+1)):badHead d x j ≤
      (if j=0 then rowTilt d x 0 else 0)+(if j= d then rowTilt d x d else 0):=by
    have:=mem_range.mp hj
    unfold badHead
    split
    · split_ifs <;> exact add_nonneg (by first | exact zbL _ hx _ | exact le_rfl)
        (by first | exact zbL _ hx _ | exact le_rfl)
    next he =>
      rcases show j=0∨ j= d by omega with rfl|rfl
      · rw [if_pos rfl]
        exact le_add_of_nonneg_right (by split <;> first | exact le_refl _ | exact zbL _ hx _)
      · rw [if_pos rfl]
        exact le_add_of_nonneg_left (by split <;> first | exact le_refl _ | exact zbL _ hx _)
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib]
  simp only [sum_ite_eq',mem_range,Nat.lt_succ_self,Nat.zero_lt_succ,↓reduceIte,hz]
  linarith only [ht]
lemma ziU (d:ℕ) (hx:0≤ x) (j:ℕ) (c:zb) :
    badTilt d x (j::c)≤ badHead d x j*(pay d c*x^c.sum)+rowTilt d x j*badTilt d x c:=by
  have hh:mixed d (j::c)↔(0< j∧ j< d)∧ mixed d c:=by simp [mixed]
  have hp:=mul_nonneg (zbL d hx j)
    (mul_nonneg (zp d c) (pow_nonneg hx c.sum))
  have ht:pay d (j::c)*x^(j::c).sum= rowTilt d x j*(pay d c*x^c.sum):=by
    rw [zdV,List.sum_cons,pow_add,rowTilt]; ring
  simp only [badTilt,badHead,hh,ht]
  by_cases h₁:0< j∧ j< d <;> by_cases h₂:mixed d c <;>
    simp [h₁,h₂]; linarith only [hp]
lemma zhm (d n:ℕ) (hx:0≤ x) (hy:x≤3) :
    (∑ c∈ pureBook d n,pay d c*x^c.sum)*(ordQ+ordP*x)^d ≤
      (n:ℝ)*(2*ordQ^d)*(ordQ+ordP*x)^(n*d):=by
  have:=zy
  have:=zbf
  have he: (∑ c∈ pureBook d n,pay d c*x^c.sum) =
      ∑ c∈ book d n,badTilt d x c:=by simp [pureBook,sum_filter,badTilt]
  rw [he]
  clear he
  induction n with
  | zero => simp [book,badTilt,mixed]
  | succ n ih =>
    let y:=ordQ+ordP*x
    have hn:0≤ y^d:=by unfold y; positivity
    have ht : ∑ c∈ book d (n+1),badTilt d x c ≤
        2*ordQ^d*y^(n*d)+y^d * ∑ c∈ book d n,badTilt d x c:=by
      rw [zbV]
      refine (sum_le_sum (fun j _ => sum_le_sum (fun c _ => ziU d hx j c))).trans ?_
      simp only [sum_add_distrib,← mul_sum,← sum_mul,zdY]
      have hr : ∑ j∈ range (d+1),rowTilt d x j= y^d:=zhx d x
      rw [hr]
      exact add_le_add (mul_le_mul_of_nonneg_right (ziT d hx hy) (by positivity)) le_rfl
    refine (mul_le_mul_of_nonneg_right ht hn).trans ?_
    rw [mul_comm (y^d),add_mul,Nat.succ_mul,pow_add,Nat.cast_add,Nat.cast_one]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right ih hn)).trans_eq (by unfold y; ring)
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zf za.zd Finset Real
open scoped Classical
variable {d n t T:ℕ}
lemma zoV (d n:ℕ) :
    (∑ c∈ pureBook d n,pay d c)≤(n:ℝ)*(2*ordQ^d):=by
  simpa [zaG] using zhm d n
    (by norm_num: (0:ℝ)≤1) (by norm_num)
lemma zoX (ht:d≤ n*d) :
    ∑ c∈ pureBook d n,zeroPay d (n*d) c≤(n:ℝ)*(2*ordQ^d):=by
  have hh:=zhm d n (by norm_num: (0:ℝ)≤3) (by norm_num)
  have:=zy
  have:=zbf
  apply le_of_mul_le_mul_right _ (by positivity: (0:ℝ)<(ordQ+ordP*3)^d)
  rw [show (∑ c∈ pureBook d n,zeroPay d (n*d) c) =
     (∑ c∈ pureBook d n,pay d c*3^c.sum)*(2^d/2^(n*d)) by
       rw [sum_mul]
       exact sum_congr rfl fun c _ => by unfold zeroPay spread; ring]
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hh (by positivity:0≤(2:ℝ)^d/2^(n*d))).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he: (ordQ+ordP*3)^(n*d)*(2^d/2^(n*d))= stretch^(n*d)*2^d:=by
    rw [stretch,div_pow]; ring
  rw [he]
  refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one zbQ.le (by linarith [zcP]) ht)
      (by positivity:0≤(2:ℝ)^d)).trans_eq ?_
  rw [← mul_pow,stretch,div_mul_cancel₀ _ (by norm_num)]
lemma zoW (ht:d≤ n*d) :
    ∑ c∈ pureBook d n,runPay d (n*d) c≤4*n*ordQ^d:=by
  simp only [zcL,sum_add_distrib]
  linarith only [zoV d n,zoX ht]
structure Tiny (d T:ℕ):Prop where
  wide:1024≤ d
  pos:0< T
  log:Real.log (T:ℝ)≤(d:ℝ)/64
lemma Tiny.zoU (h:Tiny d T) :
    (T:ℝ)*(4*T*ordQ^d*exp ((d:ℝ)/16))≤1/16:=by
  have:=zy
  have hp:=h.pos
  refine le_trans ?_ zab
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow]
  linarith only [log_le_sub_one_of_pos (by norm_num: (0:ℝ)<4),
    mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos zy) (Nat.cast_nonneg d),
    mul_le_mul_of_nonneg_right zbg.2.le (Nat.cast_nonneg d),h.log,show (1024:ℝ)≤ d by exact_mod_cast h.wide]
lemma Tiny.znB (h:Tiny d T) :
    (T:ℝ)*(2*2^d*exp (-2*d))≤1/16:=by
  have hp:=h.pos
  refine le_trans ?_ zab
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_exp,log_mul (by positivity) (by positivity),
    log_pow]
  have hl:=log_le_sub_one_of_pos (by norm_num: (0:ℝ)<2)
  linarith only [hl,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg d),h.log,
    show (1024:ℝ)≤ d by exact_mod_cast h.wide]
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zf za.zd Finset Real
open scoped Classical
variable {m d n T:ℕ} {a M N:ℝ} {P:Class m}
lemma Bound.finiteLengths (T:ℕ) (hM:0≤ M) (hm:T*M≤ N)
    (ht:∀ c v z,P c v z→ c.length< T)
    (hb:∀ n< T,Bound d a (lengthClass P n) M) :
    Bound d a P N:=by
  refine Bound.byPieces ((mul_nonneg (Nat.cast_nonneg _) hM).trans hm)
    (fun i:Fin T => hb _ i.isLt) ?_ (fun c _ _ h => ⟨⟨c.length,ht _ _ _ h⟩,h,rfl⟩)
  intro S
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => hM)) ?_
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hm
def unmarked (m d T:ℕ):Class m:=fun c v z =>
  fits d c∧ OpenRun d (width d c) v∧ width d c< T ∧ ¬mixed d c ∧ -(d:ℝ)/16≤ z
def recorded (m d T:ℕ):Class m:=fun c v z =>
  fits d c∧ OpenRun d (width d c) v∧ width d c< T∧2*(d:ℝ)≤ z
lemma zbS (hd:0< d) (c:zb):c.length≤ width d c :=
  Nat.le_mul_of_pos_right _ hd
lemma zrE (h:Tiny d T) (m:ℕ) :
    Bound d 0 (unmarked m d T) (1/16):=by
  have:=zy
  have hd:0< d:=(by norm_num:0<1024).trans_le h.wide
  refine Bound.finiteLengths T (by positivity) h.zoU
    (fun c _ _ hh => (zbS hd c).trans_lt hh.2.2.1) ?_
  intro n hn
  by_cases ht:d≤ n*d
  case neg =>
    apply Bound.void _ _ (by positivity)
    rintro c _ _ ⟨⟨_,ho,_⟩,hc⟩
    exact ht (by simpa only [width,hc] using ho.pos)
  apply Bound.ofRuns n (-(d:ℝ)/16) (pureBook d n)
  · rintro c _ _ ⟨⟨hf,ho,_,hp,hz⟩,hc⟩
    rw [width,hc] at ho
    exact ⟨mem_filter.mpr ⟨zB.mpr ⟨hc,hf⟩,hp⟩,by rw [width,hc],ho,hz⟩
  · rw [neg_div,neg_neg]
    exact mul_le_mul_of_nonneg_right ((zoW ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hn.le) (by norm_num)) (by positivity))) (exp_pos _).le
lemma zpv (h:Tiny d T) (m:ℕ) :
    Bound d 0 (recorded m d T) (1/16):=by
  have:=zy
  have hd:0< d:=(by norm_num:0<1024).trans_le h.wide
  refine Bound.finiteLengths T (by positivity) h.znB
    (fun c _ _ hh => (zbS hd c).trans_lt hh.2.2.1) ?_
  intro n _
  apply Bound.ofRuns n (2*(d:ℝ)) (book d n)
  · rintro c _ _ ⟨⟨hf,ho,_,hz⟩,hc⟩
    rw [width,hc] at ho
    exact ⟨zB.mpr ⟨hc,hf⟩,by rw [width,hc],ho,hz⟩
  · rw [zhz,neg_mul]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    have he: (2:ℝ)^d*stretch^(n*d)≤2^d :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ zbQ.le (by linarith [zcP]))
    linarith only [he,one_le_pow₀ (by norm_num: (1:ℝ)≤2) (n:=d)]
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zw Real
def quarterMass (t r:ℕ):ℝ:=(Nat.choose t r:ℝ)*(3/4)^t*(1/3)^r
def peak (a:ℕ):=quarterMass (4*a) a
def numer (x:ℝ):=9*(4*x+1)*(4*x+2)*(4*x+3)
def denom (x:ℝ):=64*(3*x+1)*(3*x+2)*(x+1)
lemma zjO (a:ℕ) :
    (4*(a+1)).choose (a+1)*((a+1)*(3*a+1)*(3*a+2)*(3*a+3)) =
    (4*a).choose a*((4*a+1)*(4*a+2)*(4*a+3)*(4*a+4)):=by
  have h₁:=Nat.choose_mul_factorial_mul_factorial (show a≤4*a by omega)
  have h₂:=Nat.choose_mul_factorial_mul_factorial (show a+1≤4*(a+1) by omega)
  rw [show 4*a-a=3*a by omega] at h₁
  rw [show 4*(a+1)-(a+1)=3*a+3 by omega,
    Nat.factorial_succ a,Nat.factorial_succ (3*a+2),Nat.factorial_succ (3*a+1),
    Nat.factorial_succ (3*a),show 4*(a+1)=4*a+4 by omega,Nat.factorial_succ (4*a+3),
    Nat.factorial_succ (4*a+2),Nat.factorial_succ (4*a+1),Nat.factorial_succ (4*a),← h₁] at h₂
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos (3*a)))
  rw [show 4*(a+1)=4*a+4 by omega]
  ring_nf at h₂ ⊢
  exact h₂
lemma zop (a:ℕ):denom a*peak (a+1)= numer a*peak a:=by
  have ht: ((4*(a+1)).choose (a+1):ℝ)*(((a:ℝ)+1)*(3*a+1)*(3*a+2)*(3*a+3)) =
      ((4*a).choose a:ℝ)*((4*(a:ℝ)+1)*(4*a+2)*(4*a+3)*(4*a+4)):=by
    exact_mod_cast zjO a
  have he: ((4*(a+1)).choose (a+1):ℝ)*((3*(a:ℝ)+1)*(3*a+2)*(3*a+3)) =
      ((4*a).choose a:ℝ)*((4*(a:ℝ)+1)*(4*a+2)*(4*a+3)*4):=by
    apply mul_left_cancel₀ (by positivity: ((a:ℝ)+1)≠0)
    linear_combination ht
  unfold peak quarterMass denom numer
  rw [show (3/4:ℝ)^(4*(a+1))=(3/4)^(4*a)*(3/4)^4 by rw [← pow_add]; congr 1,
     pow_succ (1/3:ℝ)]
  linear_combination (64/9*(3/4)^(4*a)*(3/4)^4*(1/3)^a)*he
lemma zoo {x:ℝ} (h:0≤ x) :
    (x+2)*numer x^2≤(x+1)*denom x^2:=by
  rw [← sub_nonneg,numer,denom]
  ring_nf
  positivity
open za.zf
lemma tighter (a:ℕ) (ha:1≤ a): ((a:ℝ)+1)*peak a^2≤1/2:=by
  induction a,ha using Nat.le_induction with
  | base => norm_num [peak,quarterMass,Nat.choose]
  | succ a ha ih =>
    have hd:0< denom a:=by unfold denom; positivity
    rw [Nat.cast_succ,add_assoc,show (1:ℝ)+1=2 by norm_num]
    apply le_of_mul_le_mul_left _ (pow_pos hd 2)
    rw [mul_left_comm,← mul_pow,zop,mul_pow,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (zoo (Nat.cast_nonneg a)) (sq_nonneg _)).trans ?_
    rw [mul_comm ((a:ℝ)+1),mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (sq_nonneg _)
lemma zhp (n r:ℕ) (hr:r≤ n+1) :
    ((n:ℝ)+1-r)*quarterMass (n+1) r=3/4*((n:ℝ)+1)*quarterMass n r:=by
  have h: ((n.choose r):ℝ)*(n+1)=(((n+1).choose r):ℝ)*(n+1-r):=by
    have z:=congrArg (fun j:ℕ => (j:ℝ)) (Nat.choose_mul_succ_eq n r)
    push_cast [hr] at z
    exact z
  unfold quarterMass
  rw [pow_succ]
  linear_combination-(3/4*(3/4)^n*(1/3)^r)*h
lemma zpb (n r:ℕ):quarterMass n r≤ peak r:=by
  have pos (i:ℕ):0≤ quarterMass i r:=by unfold quarterMass; positivity
  rcases le_total n (4*r) with h|h
  · refine Nat.decreasingInduction (motive:=fun i _ => quarterMass i r≤ peak r)
      ?_ le_rfl h
    intro i hi ih
    by_cases hr:r≤ i
    · have e:=zhp i r (by omega)
      have ht: (i:ℝ)+1≤4*r:=by exact_mod_cast hi
      apply le_trans _ ih
      apply le_of_mul_le_mul_left _ (show 0<(i:ℝ)+1-r by
        linarith [show (r:ℝ)≤ i by exact_mod_cast hr])
      rw [e]
      exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (pos _)
    · simpa [quarterMass,Nat.choose_eq_zero_of_lt (lt_of_not_ge hr)] using
        (show 0≤ peak r from pos (4*r))
  · induction n,h using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have ht:4*(r:ℝ)≤ n:=by exact_mod_cast hn
      refine le_trans ?_ ih
      apply le_of_mul_le_mul_left _ (show 0<(n:ℝ)+1-r by
        linarith [Nat.cast_nonneg (α:=ℝ) r])
      rw [zhp n r (by omega)]
      exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (pos _)
lemma znW (t r:ℕ) :
    avg t (fun w => mark (ones w= r))= quarterMass t r:=by
  induction t generalizing r with
  | zero => cases r <;> simp [avg,mark,ones,quarterMass]
  | succ t ih =>
    rw [avg]
    cases r with
    | zero =>
      simp only [ones,Nat.succ_ne_zero,show mark False=0 by simp [mark],ziR,ih]
      simp [quarterMass,pow_succ]
      ring
    | succ r =>
      simp only [ones,Nat.succ_inj,ih]
      simp only [quarterMass,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
      ring
lemma znX (k:ℕ) (a b:ℝ) (f g:Word→ℝ) :
    avg k (fun w => a*f w+b*g w)= a*avg k f+b*avg k g:=by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => rw [avg,ih,ih,avg,avg]; ring
lemma thin (n:ℕ) (f:ℕ→ℝ) (M:ℝ)
    (h:∀ k,avg k (fun w => f (ones w))≤ M) :
    trial n (fun w => f (ones w))≤ M:=by
  induction n generalizing f with
  | zero => exact h 0
  | succ n ih =>
    let g:=fun i => ordQ*f i+ordP*f (i+1)
    have hg (k:ℕ):avg k (fun w => g (ones w))≤ M:=by
      unfold g
      rw [znX]
      have hh:=h (k+1)
      simp only [avg,ones] at hh
      have hq:ordQ=1-ordP:=by linarith [zaG]
      rw [hq]
      linarith only [mul_le_mul_of_nonneg_left hh zbf.le,
        mul_le_mul_of_nonneg_left (h k) (show 0≤1-4*ordP by linarith [zdS])]
    have hh:=ih g hg
    unfold g at hh
    rw [zif,zig,zig] at hh
    simpa only [trial,ones] using hh
lemma zob {t r:ℕ} (hr:t≤8*r): (t:ℝ)*rowMass t r^2≤4:=by
  by_cases h:r=0
  · rw [show t=0 by omega]; norm_num
  have e:rowMass t r≤ peak r:=by
    rw [← zcJ]
    apply thin t (fun i => mark (i= r))
    intro k
    rw [znW]
    exact zpb k r
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zcK ..) e 2)
    (Nat.cast_nonneg t)).trans ?_
  have ht: (t:ℝ)≤8*r:=by exact_mod_cast hr
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (peak r)),sq_nonneg (peak r),
    tighter r (by omega)]
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zw za.Full za.zd Finset Real
variable {d t m k p r:ℕ} {b:Step} {w v u:Ring3 m}
def age (t:ℕ):=1+log (1+(t:ℝ))
lemma zM (t:ℕ):0< age t :=
  add_pos_of_pos_of_nonneg one_pos (log_nonneg (by simp))
lemma zcY (t:ℕ):age t≤1+t :=
  add_le_add le_rfl (by linarith only [log_le_sub_one_of_pos (by positivity:0<1+(t:ℝ))])
lemma ziM (hr:t≤8*r) (hp:2^(64*p)≤ t) :
    rowMass t r*(2:ℝ)^(32*p)≤2:=by
  apply le_of_pow_le_pow_left₀ (n:=2) (by norm_num) (by norm_num)
  rw [mul_pow,← pow_mul,show 32*p*2=64*p by omega,mul_comm]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hp: (2:ℝ)^(64*p)≤ t)
    (sq_nonneg _)).trans ((zob hr).trans (by norm_num))
lemma zeT (t:ℕ):age t≤1+((Nat.log 2 t:ℝ)+1)*log 2:=by
  have hh:1+(t:ℝ)≤2^(Nat.log 2 t+1):=by
    exact_mod_cast (show 1+t≤2^(Nat.log 2 t+1) by
      have:=Nat.lt_pow_succ_log_self (by decide:1<(2:ℕ)) t; omega)
  have he:=log_le_log (by positivity) hh
  rw [log_pow,Nat.cast_add,Nat.cast_one] at he
  exact add_le_add le_rfl he
lemma ziw (h:Eligible k b) (hp:unitSize (ht b)= p) :
    exp (age b.t/256)≤(2:ℝ)^p:=by
  have hh:=(zbR h.lower).2
  rw [hp] at hh
  have h₁: (ht b:ℝ)+1≤128*p:=by exact_mod_cast hh
  have h₂: (1:ℝ)≤ p:=by rw [← hp]; exact_mod_cast zcS (ht b)
  have h₃:=mul_le_mul_of_nonneg_right h₁ (log_nonneg (by norm_num: (1:ℝ)≤2))
  have h₄:=mul_le_mul_of_nonneg_left zaF (Nat.cast_nonneg p)
  rw [← le_log_iff_exp_le (by positivity),log_pow]
  unfold ht at h₃
  linarith only [zeT b.t,h₂,h₃,h₄]
lemma zix (h:1≤ ht b):age b.t≤3*(ht b:ℝ):=by
  have hh: (1:ℝ)≤ ht b:=by exact_mod_cast h
  have he:=mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num: (0:ℝ)<2))
    (show 0≤(ht b:ℝ)+1 by positivity)
  unfold ht at *
  linarith only [zeT b.t,hh,he]
lemma znG (h:Motion d (zg d w) b (zg d v))
    (g:Motion d (zg d w) b (zg d u)):v= u :=
  zhF d m (mul_left_cancel₀ (by positivity: (3:ℝ)^b.r≠0)
    (h.link.trans g.link.symm))
structure Tick (d k:ℕ) (c:zb) (v:Ring3 m) (z:ℝ) (b:Step):Prop where
  fit:fits d c
  time:b.t= width d c
  rank:b.r= c.sum
  reg:zn b
  elig:Eligible k b
  motion:Motion d (zg d (post d c v)) b (zg d v)
  zao:∃ s y,Tape d (zg d v) s y∧ Lit b s
  price : -age b.t/256≤ z
def awake (m d k:ℕ):Class m:=fun c v z => ∃ b,Tick d k c v z b
lemma Tick.pay {c:zb} {z:ℝ} (h:Tick d k c v z b) (hp:unitSize (ht b)= p) :
    cost d 0 c v z≤ za.Raw.pay d c*(2:ℝ)^p:=by
  rw [zdj]
  exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr
    (show-z≤ age b.t/256 by linarith only [h.price])).trans (ziw h.elig hp))
    (zp ..)
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zw za.Full za.zd Finset Real
open scoped Classical
variable {d m k p i:ℕ} {b:Step} {w:Ring3 m}
lemma zlr (hd:0< d) {ι:Type} (S:Finset ι)
    (c:ι→ zb) (v:ι→ Ring3 m) (z:ι→ℝ)
    (hi:Set.InjOn (fun j => (c j,v j)) ↑S)
    (hw:∀ j∈ S,post d (c j) (v j)= w)
    (hh:∀ j∈ S,Tick d k (c j) (v j) (z j) b)
    (hp:unitSize (ht b)= p) :
    ∑ j∈ S,cost d 0 (c j) (v j) (z j)≤ rowMass b.t b.r*(2:ℝ)^p:=by
  by_cases hs:S.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
    exact mul_nonneg (zcK ..) (by positivity)
  obtain ⟨l,hl⟩:=hs
  have hb:=hh l hl
  have ht:b.t/d*d= b.t:=Nat.div_mul_cancel (hb.time.symm ▸ dvd_mul_left d (c l).length)
  have hm (j) (hj:j∈ S):Motion d (zg d w) b (zg d (v j)):=by
    rw [← hw _ hj]; exact (hh j hj).motion
  have hc:Set.InjOn c ↑S:=fun _ h₁ _ h₂ he =>
    hi h₁ h₂ (Prod.ext he (znG (hm _ h₁) (hm _ h₂)))
  have hf : ∑ j∈ S,pay d (c j)≤ rowMass b.t b.r:=by
    rw [← sum_image hc,← ht]
    apply zol
    rintro e he
    obtain ⟨j,hj,rfl⟩:=mem_image.mp he
    exact ⟨zcV hd (hh j hj).fit (hh j hj).time.symm,(hh j hj).rank.symm⟩
  refine (sum_le_sum fun j hj => (hh j hj).pay hp).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hf (by positivity)
def inBand (m d k p i:ℕ):Class m:=fun c v z =>
  ∃ b,Tick d k c v z b∧ unitSize (ht b)= p∧ lane (ht b)= i
lemma zjc (h4:4∣ d) {v:Ring3 m} {c:zb} {z:ℝ}
    (h:Tick d k c v z b) (hp:unitSize (ht b)= p) :
    rowMass b.t b.r*(2:ℝ)^p≤2/2^(31*p):=by
  have _ht:4∣ b.t:=h.time.symm ▸ dvd_mul_of_dvd_right h4 c.length
  have hn:=(zbR h.elig.lower).1
  have hu:b.t≠0:=by
    intro hh
    have:=h.elig.lower
    simp [za.Full.ht,hh] at this
  rw [hp] at hn
  have hl:2^(64*p)≤ b.t:=(pow_le_pow_right₀ (by decide:1≤(2:ℕ)) hn).trans
    (Nat.pow_log_le_self _ hu)
  rw [le_div_iff₀ (by positivity),mul_assoc,← pow_add,show p+31*p=32*p by omega]
  exact ziM h.reg.1 hl
lemma zja (hd:0< d) (h4:4∣ d) (hK:d≤2^(2^k))
    (m p i:ℕ) :
    Bound d 0 (inBand m d k p i) (2/2^(13*p)):=by
  refine ⟨by positivity,?_⟩
  intro ι S c v z w hi hw hh
  by_cases hs:S.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]; positivity
  have:Nonempty Step:=⟨⟨0,0,0⟩⟩
  choose! u hu using hh
  let R:=S.image u
  have ht (b) (hb:b∈ R):∃ j∈ S,
      Tick d k (c j) (v j) (z j) b∧ unitSize (ht b)= p∧ lane (ht b)= i:=by
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hb
    exact ⟨j,hj,hu j hj⟩
  obtain ⟨j,hj⟩:=hs
  obtain ⟨h₀,hp,_⟩:=hu j hj
  have hpos:0< p:=hp ▸ zcS _
  have hpk:2^k≤ p:=by
    rw [← hp]
    exact pow_le_pow_right₀ (by decide) (zeY h₀.elig)
  have hc:R.card≤2^(18*p):=by
    apply zjq (x:=zg d w) (i:=i) hpos hpk hK
    intro b hb
    obtain ⟨j,hj,h,hp,hi⟩:=ht b hb
    obtain ⟨s,y,hs,hf⟩:=h.zao
    exact ⟨h.reg,hp,hi,h.elig,_,s,y,by rw [← hw _ hj]; exact h.motion,hs,hf⟩
  have he (b) (hb:b∈ R) :
      ∑ j∈ S with u j= b,cost d 0 (c j) (v j) (z j)≤2/2^(31*p):=by
    obtain ⟨l,hl,h,hp,_⟩:=ht b hb
    refine le_trans (zlr (k:=k) hd _ c v z
      (hi.mono (filter_subset _ _)) (fun j hj => hw j (mem_filter.mp hj).1) ?_ hp)
        (zjc h4 h hp)
    intro j hj
    obtain ⟨hj',rfl⟩:=mem_filter.mp hj
    exact (hu j hj').1
  rw [← sum_fiberwise_of_maps_to (fun j hj => mem_image_of_mem u hj)]
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hc: (R.card:ℝ)≤2^(18*p))
    (by positivity: (0:ℝ)≤2/2^(31*p))).trans_eq ?_
  rw [show 31*p=18*p+13*p by omega,pow_add]
  field_simp
end za.Raw
end
noncomputable section
namespace za.Raw
open za.Full za.zf za.zd Finset Real
open scoped Classical
variable {d m k p i t:ℕ}
def atUnit (m d k p:ℕ):Class m:=fun c v z =>
  ∃ i:Fin 64,inBand m d k p i.val c v z
lemma zrC (hd:0< d) (h4:4∣ d) (hK:d≤2^(2^k))
    (m p:ℕ) :
    Bound d 0 (atUnit m d k (p+1)) ((1/64)*(1/2)^p):=by
  refine Bound.byPieces (by positivity) (fun i:Fin 64 => zja hd h4 hK m (p+1) i)
    ?_ (fun _ _ _ h => h)
  intro S
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => by positivity)) ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,one_div,one_div,inv_pow]
  have he: (2:ℝ)^(p+13)≤2^(13*(p+1)):=pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at he
  field_simp
  push_cast
  linarith only [he]
lemma ziS (hd:0< d) (h4:4∣ d) (hK:d≤2^(2^k)) (m:ℕ) :
    Bound d 0 (awake m d k) (1/16):=by
  refine Bound.byPieces (by norm_num) (zrC hd h4 hK m) ?_ ?_
  · intro S
    rw [← mul_sum]
    linarith only [zdx S]
  · rintro c v z ⟨b,h⟩
    exact ⟨unitSize (ht b)-1,⟨lane _,(zdB h.elig.lower).1⟩,b,h,
      (Nat.sub_add_cancel (zcS _)).symm,rfl⟩
def posted (m d:ℕ):Class m:=fun c v z =>
  fits d c∧ OpenRun d (width d c) v∧8*d≤ width d c∧8*age (width d c)≤ z
lemma zcn {i j:ℕ} (h:i≤ j):label i≤ label j :=
  mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr h))) (by norm_num)
lemma zmA (t:ℕ):8+label t≤8*age t:=by
  unfold label age
  linarith only [log_nonneg (by simp:1≤1+(t:ℝ))]
lemma zoC (hd:0< d) (m:ℕ):Bound d 0 (posted m d) (1/16):=by
  let F:=fun n:ℕ => (fun c (v:Ring3 m) (z:ℝ) =>
    c∈ book d n∧ OpenRun d (n*d) v∧8*d≤ n*d∧8≤ z:Class m)
  have hb (n):Bound d 0 (F n) (2*exp (-8)):=by
    by_cases ht:8*d≤ n*d
    case neg => exact Bound.void _ _ (by positivity) (fun _ _ _ h => ht h.2.2.1)
    refine Bound.ofRuns n 8 (book d n) ?_
      (mul_le_mul_of_nonneg_right (zpU ht) (exp_pos _).le)
    exact fun _ _ _ h => ⟨h.1,zX h.1,h.2.1,h.2.2.2⟩
  refine (Bound.labels le_rfl hb (P:=posted m d) ?_).weaken ?_
  · rintro c v z ⟨hf,ho,ht,hz⟩
    exact ⟨c.length,8,⟨zgz hf,ho,ht,le_rfl⟩,
      (add_le_add le_rfl (zcn (zbS hd c))).trans ((zmA _).trans hz)⟩
  · rw [show (-8:ℝ) = -4 + -4 by norm_num,exp_add]
    linarith only [mul_le_mul zab zab (exp_pos _).le (by norm_num)]
def longRow (m d k:ℕ):Class m:=fun c v z =>
  awake m d k c v z∨ posted m d c v z
lemma zdK (hd:0< d) (h4:4∣ d) (hK:d≤2^(2^k)) (m:ℕ) :
    Bound d 0 (longRow m d k) (1/8) :=
  ((ziS hd h4 hK m).union (zoC hd m)
    (R:=longRow m d k) (fun _ _ _ h => h)).weaken (by norm_num)
def rowFee (lit:Prop) (t:ℕ) [Decidable lit]:ℝ:=if lit then 0 else 16*age t
lemma zgQ (c:zb) (v:Ring3 m) (b:Step) (s:List Step) (y:ℝ)
    (hf:fits d c) (ho:OpenRun d (width d c) v)
    (ht:b.t= width d c) (hr:b.r= c.sum) (he:Eligible k b) (hg:zn b)
    (hw:8*d≤ b.t) (hm:Motion d (zg d (post d c v)) b (zg d v))
    (hs:Tape d (zg d v) s y) :
    longRow m d k c v (rowFee (Lit b s) b.t-age b.t/256):=by
  unfold rowFee
  split
  next hl =>
    exact Or.inl ⟨b,hf,ht,hr,hg,he,hm,⟨s,y,hs,hl⟩,by linarith⟩
  next =>
    exact Or.inr ⟨hf,ho,ht ▸ hw,by rw [← ht]; linarith only [zM b.t]⟩
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zd za.Prefix Finset Real
def wave (x:ℝ) (a:ℕ):=Complex.exp (((x*a*(2*π):ℝ):ℂ)*Complex.I)
lemma zeM (x:ℝ) (a:ℕ) : ‖wave x a‖ = 1:=Complex.norm_exp_ofReal_mul_I _
lemma zrK (x:ℝ) (a b:ℕ):wave x (a+b)= wave x a*wave x b:=by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma zrL {x:ℝ} {a b k:ℕ} (he:wave x a= wave x b) (hk:a= b+k) :
    ∃ n:ℤ,x*k= n:=by
  rw [hk,zrK] at he
  have h:wave x k=1:=mul_left_cancel₀ (Complex.exp_ne_zero _)
    (he.trans (mul_one _).symm)
  obtain ⟨n,hn⟩:=Complex.exp_eq_one_iff.mp h
  have he': (x:ℂ)*(k:ℂ)=(n:ℂ):=by
    apply mul_right_cancel₀ (show (2*π*Complex.I:ℂ)≠0 by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))
        Complex.I_ne_zero)
    push_cast at hn
    exact (by ring_nf at hn ⊢; exact hn)
  exact ⟨n,by exact_mod_cast he'⟩
lemma zrD {z w:ℂ} (hz : ‖z‖=1) (hw : ‖w‖=1) (hh:2 ≤ ‖z+w‖):z= w:=by
  have he : ‖z+w‖^2 + ‖z-w‖^2=2*‖z‖^2+2*‖w‖^2:=by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im]
    ring
  rw [hz,hw] at he
  have ht:=pow_le_pow_left₀ (by norm_num) hh 2
  have ho : ‖z-w‖^2=0:=le_antisymm (by linarith only [he,ht]) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ho))
lemma zoy {I:Finset ℕ} {x:ℝ}
    (h: (I.card:ℝ) ≤ ‖∑ a∈ I,wave x a‖) {a b:ℕ} (ha:a∈ I) (hb:b∈ I) :
    wave x a= wave x b:=by
  by_cases he:b= a
  · rw [he]
  let J:=I.erase a
  have hb':b∈ J:=mem_erase.mpr ⟨he,hb⟩
  have h₁:=norm_sum_le (s:=J.erase b) (f:=wave x)
  simp only [zeM,sum_const,nsmul_eq_mul,mul_one] at h₁
  have h₂: ((J.erase b).card:ℝ)+2= I.card:=by
    exact_mod_cast (show (J.erase b).card+2= I.card by
      have:=card_erase_add_one ha
      have:=card_erase_add_one hb'
      unfold J at *
      omega)
  rw [← sum_erase_add _ _ ha,← sum_erase_add _ _ hb',add_assoc,add_comm (wave x b)] at h
  apply zrD (zeM ..) (zeM ..)
  exact le_of_add_le_add_left
    (show ((J.erase b).card:ℝ)+2≤(J.erase b).card + ‖wave x a+wave x b‖ by
      rw [h₂]
      exact (h.trans (norm_add_le _ _)).trans (add_le_add h₁ le_rfl))
def modulus (p:Block) (x:ℝ):ℝ :=‖∑ a∈ p.alphabet,wave x a‖ / size p
lemma zkc (p:Block):Continuous (modulus p):=by
  unfold modulus wave
  exact (continuous_finsetSum _ (fun a _ => by fun_prop)).norm.div_const _
lemma zmP {m:ℕ} (p:Block) (v:Ring3 m) :
    level p v= modulus p (zk (advance p.t 0 v)):=by
  simp only [zbk,rawSum,zou,modulus,wave]
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zf za.zd za.Full Finset Real
variable {d j:ℕ} {x:ℝ}
lemma zrb (u v:Word) :
    code (u++(true::false::v)) =
      code (u++(false::true::v))+2^v.length*3^ones u:=by
  simp only [zbZ,code,List.length_cons,pow_succ]
  ring
lemma zgO (h:1≤ modulus (letter d j) x) (hj:j≤ d) (u v:Word)
    (hl:u.length+v.length+2= d) (hc:ones u+ones v+1= j) :
    ∃ n:ℤ,x*((2^v.length*3^ones u:ℕ):ℝ)= n:=by
  rw [modulus,le_div_iff₀ (zv _),one_mul] at h
  have h₁:u++(true::false::v)∈ zu d j:=by
    rw [zE,zbH]
    simp only [ones,List.length_append,List.length_cons]
    omega
  have h₂:u++(false::true::v)∈ zu d j:=by
    rw [zE,zbH]
    simp only [ones,List.length_append,List.length_cons]
    omega
  unfold size at h
  rw [zbT hj] at h
  exact zrL (zoy h (mem_image_of_mem _ h₁) (mem_image_of_mem _ h₂))
    (zrb u v)
lemma znT {a b:ℕ} (h₂:∃ n:ℤ,x*((2^a:ℕ):ℝ)= n)
    (h₃:∃ n:ℤ,x*((3^b:ℕ):ℝ)= n):∃ n:ℤ,x= n:=by
  obtain ⟨u,hu⟩:=h₂
  obtain ⟨v,hv⟩:=h₃
  obtain ⟨s,t,hst⟩:=(prime23.pow:IsCoprime ((2:ℤ)^a) ((3:ℤ)^b))
  have he: (s:ℝ)*2^a+t*3^b=1:=by exact_mod_cast hst
  refine ⟨s*u+t*v,?_⟩
  push_cast at hu hv ⊢
  linear_combination (s:ℝ)*hu+(t:ℝ)*hv-x*he
lemma znE (hj:0< j) (hd:j< d) (hx:x≠0) (hs : |x| ≤ 1/2) :
    modulus (letter d j) x<1:=by
  by_contra! h
  obtain ⟨u,hu⟩:=zbC (show 0≤ d-j-1 from Nat.zero_le _)
  obtain ⟨v,hv⟩:=zbC (show j-1≤ j-1 from le_rfl)
  obtain ⟨w,hw⟩:=zbC (show j-1≤ d-2 by omega)
  obtain ⟨hu₁,hu₂⟩:=zE.mp hu
  obtain ⟨hv₁,hv₂⟩:=zE.mp hv
  obtain ⟨hw₁,hw₂⟩:=zE.mp hw
  have h₁:=zgO h hd.le u v (by omega) (by omega)
  have h₂:=zgO h hd.le w [] (by simp; omega) (by simp [ones]; omega)
  simp only [hu₂,List.length_nil,pow_zero,mul_one,one_mul] at h₁ h₂
  obtain ⟨n,rfl⟩:=znT h₁ h₂
  have hn:n≠0:=by exact_mod_cast hx
  have hh: (1:ℝ) ≤ |(n:ℝ)| :=by
    exact_mod_cast (show (1:ℤ) ≤ |n| by have:=abs_pos.mpr hn; omega)
  linarith only [hh,hs]
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zd za.Prefix za.Full Finset Real
variable {d j m:ℕ} {v:Ring3 m}
def zj (d:ℕ):ℝ:=1/(2*3^d)
lemma zek (d:ℕ):0< zj d:=by unfold zj; positivity
lemma zlF (hj:0< j) (hd:j< d) :
    ∃ q:ℝ,q<1∧∀ x,zj d ≤ |x| → |x| ≤ 1/2→ modulus (letter d j) x≤ q:=by
  let A:Set ℝ:=Set.Icc (-(1/2)) (1/2) ∩ {x | zj d ≤ |x|}
  have hc:IsCompact A:=isCompact_Icc.inter_right
    (isClosed_le continuous_const continuous_abs)
  by_cases h:A.Nonempty
  · obtain ⟨x,hx,hm⟩:=hc.exists_isMaxOn h (zkc (letter d j)).continuousOn
    exact ⟨_,znE hj hd (abs_pos.mp ((zek d).trans_le hx.2)) (abs_le.mpr hx.1),
      fun _ h₁ h₂ => hm ⟨abs_le.mp h₂,h₁⟩⟩
  exact ⟨0,zero_lt_one,fun x h₁ h₂ => (h ⟨x,abs_le.mp h₂,h₁⟩).elim⟩
def zax (d:ℕ) (g:ℝ):Prop :=
  ∀ j,0< j→ j< d→∀ x,zj d ≤ |x| → |x| ≤ 1/2 →
    modulus (letter d j) x≤ exp (-g)
lemma zov (hd:0< d):∃ g:ℝ,0< g∧ zax d g:=by
  have h (j:ℕ) (_:j∈ range d):∃ q:ℝ,q<1 ∧
      (0< j→ j< d→∀ x,zj d ≤ |x| → |x| ≤ 1/2→ modulus (letter d j) x≤ q):=by
    by_cases he:0< j∧ j< d
    · obtain ⟨q,hq,hx⟩:=zlF he.1 he.2
      exact ⟨q,hq,fun _ _ => hx⟩
    exact ⟨0,zero_lt_one,fun h₁ h₂ => (he ⟨h₁,h₂⟩).elim⟩
  choose! q hq using h
  obtain ⟨i,hi,hm⟩:=exists_max_image (range d) q ⟨0,mem_range.mpr hd⟩
  let u:=max (q i) (1/2)
  have hu:0< u:=lt_max_of_lt_right (by norm_num)
  have hv:u<1:=max_lt (hq i hi).1 (by norm_num)
  refine ⟨-log u,neg_pos.mpr (log_neg hu hv),?_⟩
  intro j hj he x h₁ h₂
  rw [neg_neg,exp_log hu]
  exact ((hq j (mem_range.mpr he)).2 hj he x h₁ h₂).trans
    ((hm j (mem_range.mpr he)).trans (le_max_left ..))
lemma zfj (hv : |zk v| < zj d) {k:ℕ} (hk:k≤3^d) :
    ((k:Ring3 m)*v).valMinAbs=(k:ℤ)*v.valMinAbs:=by
  rw [ZMod.valMinAbs_spec]
  refine ⟨by rw [Int.cast_mul,ZMod.coe_valMinAbs,Int.cast_natCast],?_⟩
  have he: (k:ℝ)*|zk v| < 1/2:=by
    refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hk: (k:ℝ)≤3^d)
      (abs_nonneg _)).trans_lt ?_
    refine (mul_lt_mul_of_pos_left hv (by positivity: (0:ℝ)<3^d)).trans_eq ?_
    unfold zj
    field_simp
  rw [zk,abs_div,abs_of_pos (by positivity:0<(3:ℝ)^m),← mul_div_assoc,
    div_lt_div_iff₀ (by positivity) (by norm_num),one_mul] at he
  have hh : |((k:ℤ)*v.valMinAbs)*2| < ((3^m:ℕ):ℤ):=by
    rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg k),abs_of_pos (by norm_num: (0:ℤ)<2)]
    exact_mod_cast he
  exact ⟨(abs_lt.mp hh).1,(abs_lt.mp hh).2.le⟩
lemma lifts (hj:j≤ d) (hv : |zk (advance d 0 v)| < zj d) :
    ∃ a:ℤ,v.valMinAbs=2^d*a∧(advance d j v).valMinAbs=3^j*a:=by
  have h₁:=zfj hv (pow_le_pow_left₀ (by decide: (0:ℕ)≤2) (by decide) d)
  have h₂:=zfj hv (pow_le_pow_right₀ (by decide: (1:ℕ)≤3) hj)
  push_cast at h₁ h₂
  have he: (3:Ring3 m)^j*advance d 0 v= advance d j v:=by
    apply zav d
    rw [mul_left_comm,zC,pow_zero,one_mul,zC]
  rw [zC,pow_zero,one_mul] at h₁
  rw [he] at h₂
  exact ⟨_,h₁,h₂⟩
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zd za.Prefix za.Full Real
variable {d m j:ℕ} {v:Ring3 m} {c:zb} {g:ℝ}
lemma zrd (hj:j≤ d) (hv : |zk (advance d 0 v)| < zj d)
    (hf : ¬(2:ℤ)^width d (j::c)∣ v.valMinAbs) :
    ¬ (2:ℤ)^width d c∣(advance d j v).valMinAbs:=by
  obtain ⟨a,ha,hb⟩:=lifts hj hv
  rw [hb]
  intro he
  apply hf
  rw [ha,zbr,pow_add]
  exact mul_dvd_mul_left _ (prime23.pow.dvd_of_dvd_mul_left he)
lemma znj (h:zax d g) (hc:mixed d c)
    (hv : ¬(2:ℤ)^width d c∣ v.valMinAbs):ze d c v≤ exp (-g):=by
  induction c generalizing v with
  | nil => simp at hv
  | cons j c ih =>
    obtain ⟨hj,hd⟩:=hc j (by simp)
    rw [ze]
    rcases lt_or_ge |zk (advance d 0 v)| (zj d) with hh|hh
    · have ht:mixed d c:=fun i hi => hc i (List.mem_cons_of_mem _ hi)
      exact (mul_le_of_le_one_left (zU ..).1 (zgK ..)).trans
        (ih ht (zrd hd.le hh hv))
    · refine (mul_le_of_le_one_right (zcq ..) (zU ..).2).trans ?_
      rw [zmP]
      exact h _ hj hd _ hh (zba _)
lemma znl (h:zax d g) (hc:mixed d c)
    (hv:Canonical d (width d c) v):ze d c v≤ exp (-g) :=
  znj h hc hv.stop
end za.Raw
end
noncomputable section
namespace za.Raw
open za.Full za.zd Real
open scoped Classical
structure zr (m:ℕ) where
  c:zb
  v:Ring3 m
  b:Step
  fee:ℝ
abbrev Trail (m:ℕ):=List (zr m)
variable {m d:ℕ} {a:zr m} {s u:Trail m} {v w x:Ring3 m}
  {e:zb} {l:List Step}
def zr.exit (d:ℕ) (a:zr m):=post d a.c a.v
structure Checked (d:ℕ) (a:zr m):Prop where
  fit:fits d a.c
  canon:Canonical d (width d a.c) a.v
  time:a.b.t= width d a.c
  rank:a.b.r= a.c.sum
  motion:Motion d (zg d (a.exit d)) a.b (zg d a.v)
inductive Trace (d:ℕ) {m:ℕ}:List Step→ Ring3 m→ Trail m→ Ring3 m→ Prop
  | nil (l:List Step) (v:Ring3 m):Trace d l v [] v
  | cons {l:List Step} {a:zr m} {s:Trail m} {w:Ring3 m} :
      Checked d a→ a.fee= rowFee (Lit a.b l) a.b.t →
      Trace d (a.b::l) (a.exit d) s w→ Trace d l a.v (a::s) w
structure Last (d:ℕ) (w:Ring3 m) (e:zb):Prop where
  fit:fits d e
  openRun:OpenRun d (width d e) w
  ending:post d e w=0
structure zs (d:ℕ) (v:Ring3 m) (s:Trail m) (e:zb) (w:Ring3 m):Prop where
  trace:Trace d [] v s w
  last:Last d w e
def flat (s:Trail m):=s.flatMap zr.c
def ticks (s:Trail m):=s.map zr.b
def revs (s:Trail m):=(ticks s).reverse
def fuel (s:Trail m):=zD (revs s)
def total (d:ℕ) (s:Trail m) (e:zb):=fuel s+width d e
def mass {α:Type} (f:α→ℝ) (s:List α):=(s.map f).sum
@[simp] lemma zgg (m:ℕ):flat ([]:Trail m) = []:=rfl
@[simp] lemma zaA (a:zr m) (s:Trail m):flat (a::s)= a.c ++ flat s:=rfl
@[simp] lemma zls (s u:Trail m):flat (s++u)= flat s ++ flat u :=
  List.flatMap_append
@[simp] lemma zrZ (m:ℕ):revs ([]:Trail m) = []:=rfl
@[simp] lemma zcI (a:zr m) (s:Trail m):revs (a::s)= revs s ++ [a.b] :=
  List.reverse_cons ..
@[simp] lemma zrY (s u:Trail m) :
    revs (s++u)= revs u ++ revs s:=by simp [revs,ticks]
@[simp] lemma zgm (m:ℕ):fuel ([]:Trail m)=0:=rfl
@[simp] lemma zaC (a:zr m) (s:Trail m) :
    fuel (a::s)= toll a.b+fuel s:=by simp [fuel,zD,add_comm]
@[simp] lemma zgl (s u:Trail m):fuel (s++u)= fuel s+fuel u:=by
  simp [fuel,add_comm]
@[simp] lemma zbD {α:Type} (f:α→ℝ):mass f []=0:=rfl
@[simp] lemma zq {α:Type} (f:α→ℝ) (a:α) (s:List α) :
    mass f (a::s)= f a+mass f s:=rfl
@[simp] lemma zF {α:Type} (f:α→ℝ) (s t:List α) :
    mass f (s++t)= mass f s+mass f t:=by simp [mass]
lemma zN {α:Type} {f:α→ℝ} {s:List α}
    (h:∀ a∈ s,0≤ f a):0≤ mass f s :=
  List.sum_nonneg (fun _ hh => by obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hh; exact h a ha)
lemma zaP (s:Trail m):0≤ fuel s:=zaK _
lemma zbq (d:ℕ) (s:Trail m) (e:zb):0≤ total d s e :=
  add_nonneg (zaP _) (Nat.cast_nonneg _)
lemma Trace.exit (h:Trace d l v s w):post d (flat s) v= w:=by
  induction h with
  | nil => simp
  | cons _ _ _ ih => rw [zaA,zY]; exact ih
lemma Trace.tape (h:Trace d l v s w) {y:ℝ} (hl:Tape d (zg d v) l y) :
    Tape d (zg d w) (revs s ++ l) y:=by
  induction h with
  | nil => exact hl
  | cons ha _ _ ih =>
    rw [zcI,List.append_assoc,List.singleton_append]
    exact ih (.cons ha.motion hl)
lemma zs.tape (h:zs d v s e w) :
    Tape d (zg d w) (revs s) (zg d v):=by
  simpa using h.trace.tape (.nil _)
lemma Trace.zkI (h:Trace d l v s w):elapsed (revs s)= width d (flat s):=by
  induction h with
  | nil => simp [elapsed]
  | cons ha _ _ ih => simp only [zcI,zdn,elapsed,ih,ha.time,
      zaA,zan,Nat.zero_add,Nat.add_comm]
end za.Raw
end
noncomputable section
namespace za.Raw
open za.Full za.zd Finset Real
open scoped Classical
variable {m d n:ℕ} {v:Ring3 m} {c p q:zb}
structure Halt (d:ℕ) (c:zb) (v:Ring3 m):Prop where
  fit:fits d c
  endAt:post d c v=0
  alive:∀ a b:zb,c= a++b→ b ≠ []→ post d a v≠0
  nonempty:c ≠ []
lemma Halt.live (h:Halt d c v):v≠0:=by
  simpa using h.alive [] c rfl h.nonempty
lemma Halt.suffix (h:Halt d (p++q) v) (hq:q ≠ []) :
    Halt d q (post d p v):=by
  refine ⟨(zaN.mp h.fit).2,by rw [← zY]; exact h.endAt,?_,hq⟩
  intro a b he hb
  rw [← zY]
  exact h.alive _ b (by rw [List.append_assoc,he]) hb
lemma zjB (hv:v≠0) (hn:0< n) (d:ℕ) :
    ∃ i,0< i∧ i≤ n∧ OpenRun d (i*d) v∧(i= n∨ Canonical d (i*d) v):=by
  let A:=(Icc 1 n).filter (fun i => (2:ℤ)^(i*d-d)∣ v.valMinAbs)
  have hA:A.Nonempty:=⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hn⟩,by simp⟩⟩
  let i:=A.max' hA
  obtain ⟨h₁,h₂⟩:=mem_filter.mp (show i∈ A from max'_mem _ hA)
  obtain ⟨hi,hj⟩:=mem_Icc.mp h₁
  have ho:OpenRun d (i*d) v :=
    ⟨Nat.le_mul_of_pos_left _ hi,dvd_mul_left _ _,hv,h₂⟩
  refine ⟨i,hi,hj,ho,?_⟩
  rcases hj.eq_or_lt with he|he
  · exact Or.inl he
  refine Or.inr ⟨ho,?_⟩
  intro hh
  have hm:i+1∈ A:=mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by omega,he⟩,by simpa only [Nat.succ_mul,Nat.add_sub_cancel] using hh⟩
  exact (Nat.not_succ_le_self i) (le_max' _ _ hm)
lemma parse {c:zb} {v:Ring3 m} (h:Halt d c v) (l:List Step) :
    ∃ (s:Trail m) (e:zb) (w:Ring3 m),c= flat s ++ e ∧
      Trace d l v s w∧ Last d w e:=by
  have hn:=List.length_pos_iff.mpr h.nonempty
  obtain ⟨i,hi,hj,ho,he⟩:=zjB h.live hn d
  rcases he with rfl|hc
  · exact ⟨[],c,v,rfl,.nil _ v,⟨h.fit,ho,h.endAt⟩⟩
  by_cases he:i= c.length
  · subst i
    exact ⟨[],c,v,rfl,.nil _ v,⟨h.fit,ho,h.endAt⟩⟩
  let p:=c.take i
  let q:=c.drop i
  have hp:p.length= i:=by simp [p,min_eq_left hj]
  have hq:q.length= c.length-i:=List.length_drop
  have hq':q ≠ []:=List.length_pos_iff.mp (by omega)
  have hs:p++q= c:=List.take_append_drop i c
  have hall:Halt d (p++q) v:=hs.symm ▸ h
  have hf:=(zaN.mp hall.fit).1
  have ht:Canonical d (width d p) v:=by rw [width,hp]; exact hc
  obtain ⟨r,hr⟩:=ht.motion hf.bound
  let b:Step:=⟨width d p,p.sum,r⟩
  let a:zr m:=⟨p,v,b,rowFee (Lit b l) b.t⟩
  have ha:Checked d a:=⟨hf,ht,rfl,rfl,hr⟩
  obtain ⟨s,e,w,he',ht',hl⟩:=parse (hall.suffix hq') (b::l)
  exact ⟨a::s,e,w,by rw [zaA,List.append_assoc,← he']; exact hs.symm,
    .cons ha rfl ht',hl⟩
termination_by c.length
decreasing_by rw [List.length_drop]; omega
lemma zmv (h:Halt d c v) :
    ∃ (s:Trail m) (e:zb) (w:Ring3 m),c= flat s ++ e∧ zs d v s e w:=by
  obtain ⟨s,e,w,he,ht,hl⟩:=parse h []
  exact ⟨s,e,w,he,ht,hl⟩
end za.Raw
end
noncomputable section
namespace za.Raw
open za.Full za.zd za.Prefix Real
variable {m d n t r:ℕ} {v w:Ring3 m} {s:Trail m} {l:List Step} {e:zb}
lemma kill {u:ℕ}:advance t r v=0↔ advance u r v=0:=by
  suffices h:∀ j,advance j r v=0↔(3:Ring3 m)^r*v=0 from
    (h t).trans (h u).symm
  intro j
  constructor
  · intro he; rw [← zC j,he,mul_zero]
  · intro he; apply zav j; rw [zC,he,mul_zero]
lemma zgD (hr:m≤ r) (v:Ring3 m) (t:ℕ):advance t r v=0:=by
  apply zav t
  have h: (3:Ring3 m)^m=0:=by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (3^m)
  rw [zC,show r= m+(r-m) by omega,pow_add,h,zero_mul,zero_mul,mul_zero]
lemma zs.zmC (h:zs d v s e w): (flat s).sum< m:=by
  by_contra! hn
  exact h.last.openRun.nonzero (h.trace.exit.symm.trans (zgD hn v _))
lemma OpenRun.demand (h:OpenRun d t v) (he:advance t n v=0) :
    2^t≤(2:ℝ)^d*3^n:=by
  obtain ⟨k,hk⟩:=mesh h.pos h.divides n
  rw [he,zg,zbY,mul_zero,zero_add] at hk
  have hn: (k:ℝ)≠0:=hk ▸ mul_ne_zero (zbl d t n).ne' (zjv h.nonzero)
  have hi:k≠0:=by exact_mod_cast hn
  have hh: (1:ℝ) ≤ |(k:ℝ)| :=by
    exact_mod_cast (show (1:ℤ) ≤ |k| by have:=abs_pos.mpr hi; omega)
  rw [← hk,abs_mul,abs_of_pos (zbl ..)] at hh
  exact (one_le_div (by positivity)).mp (hh.trans
    (mul_le_of_le_one_right (zbl ..).le ((zba _).trans (by norm_num))))
lemma OpenRun.enough (h:OpenRun d t v) (he:advance t n v=0) :
    5*t≤5*d+8*n:=by
  have hh:=pow_le_pow_left₀ (by positivity) (h.demand he) 5
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm n 5,pow_mul (3:ℝ)] at hh
  have ht: (2:ℝ)^(t*5)≤2^(d*5+8*n):=by
    rw [pow_add,pow_mul (2:ℝ) 8]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity))
  have he':=(pow_le_pow_iff_right₀ (by norm_num: (1:ℝ)<2)).mp ht
  omega
lemma Checked.demand {a:zr m} (h:Checked d a)
    (he:post d e (a.exit d)=0) :
    5*a.b.t≤5*d+8*(a.b.r+e.sum):=by
  have hh:post d (a.c++e) a.v=0:=by rw [zY]; exact he
  rw [post,List.sum_append] at hh
  rw [h.time,h.rank]
  exact h.canon.toOpenRun.enough (kill.mpr hh)
lemma Trace.ending (h:Trace d l v s w) (he:Last d w e) :
    post d (flat s++e) v=0:=by rw [zY,h.exit,he.ending]
lemma Trace.fit (h:Trace d l v s w):fits d (flat s):=by
  induction h with
  | nil => exact zge d
  | cons ha _ _ ih => exact zaN.mpr ⟨ha.fit,ih⟩
lemma Last.positive (h:Last d w e) (hd:0< d):1≤ width d e :=
  hd.trans_le h.openRun.pos
lemma zs.positive (h:zs d v s e w) (hd:0< d) :
    1≤ total d s e:=by
  exact le_add_of_nonneg_of_le (zaP _) (by exact_mod_cast h.last.positive hd)
end za.Raw
end
noncomputable section
namespace za.Raw
open za.Full za.zd Real
variable {d t n r:ℕ} {b:Step}
lemma zah (t:ℕ):1≤ age t :=
  le_add_of_nonneg_right (log_nonneg (by simp))
lemma zeU (h:n≤ t):age n≤ age t :=
  add_le_add le_rfl (log_le_log (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr h)))
lemma zcs {x:ℝ} (hx:1≤ x): (1+log x)^2≤4*x:=by
  have he:1+log x≤2*exp (log x/2):=by
    linarith only [add_one_le_exp (log x/2)]
  have hp:=pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg hx)) he 2
  rw [mul_pow,← exp_nat_mul,show ((2:ℕ):ℝ)*(log x/2)= log x by push_cast; ring,
    exp_log (by linarith only [hx])] at hp
  exact hp.trans_eq (by norm_num)
lemma zeV (n:ℕ):age n^2≤4*(1+(n:ℝ)):=zcs (by simp)
lemma zeS (n t:ℕ) :
    (age n-age t)*(1+t)≤(n:ℝ)-t:=by
  have hp:0<1+(n:ℝ):=by positivity
  have ht:0<1+(t:ℝ):=by positivity
  have hh:=log_le_sub_one_of_pos (div_pos hp ht)
  rw [log_div hp.ne' ht.ne',le_sub_iff_add_le,le_div_iff₀ ht] at hh
  unfold age
  linarith only [hh]
lemma ziy (n r:ℕ) :
    (age (r+n)^2-age n^2)*(1+n)≤2*r*age (r+n):=by
  have h:=zeS (r+n) n
  push_cast at h
  have he: (age (r+n)-age n)*(1+n)≤ r:=by linarith only [h]
  have hu:=mul_le_mul_of_nonneg_left he (add_nonneg (zM (r+n)).le (zM n).le)
  have hv:=mul_le_mul_of_nonneg_left (zeU (Nat.le_add_left n r)) (Nat.cast_nonneg r)
  linarith only [hu,hv]
lemma ziz {D:ℝ} (hr:r≤ t) (ht: (t:ℝ)≤ D*(1+n)) :
    age (r+n)^2≤ age n^2+2*(D+1)*age t:=by
  have h:=zeS (r+n) t
  push_cast at h
  have he: (r:ℝ)*age (r+n)≤ r*age t+n:=by
    rcases le_total (age (r+n)) (age t) with hl|hl
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)
    have hr': (r:ℝ)≤ t:=by exact_mod_cast hr
    have hm:=mul_le_mul_of_nonneg_left (show (r:ℝ)≤1+t by linarith)
      (sub_nonneg.mpr hl)
    linarith only [hm,h,hr']
  have hg:=mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hr).trans ht) (zM t).le
  have ha:=mul_le_mul_of_nonneg_left (zah t) (Nat.cast_nonneg n)
  apply le_of_mul_le_mul_right _ (by positivity: (0:ℝ)<1+n)
  linarith only [ziy n r,he,hg,ha,zM t]
def coeff (d:ℕ):ℝ:=2*((10+5*(d:ℝ))+1)
lemma zdg (d:ℕ):12≤ coeff d:=by unfold coeff; linarith only [Nat.cast_nonneg (α:=ℝ) d]
lemma zbp (b:Step):age b.t≤ toll b:=by
  have:=zM b.t
  unfold toll age at *
  split <;> linarith only [this,Nat.cast_nonneg (α:=ℝ) b.t]
lemma zeJ (b:Step):1≤ toll b:=(zah _).trans (zbp b)
lemma zcD (hr:b.r≤ b.t) (hd:5*b.t≤5*d+8*(b.r+n)) :
    age (b.r+n)^2≤ age n^2+coeff d*toll b:=by
  by_cases hh:b.t≤10*n+5*d
  · have ht: (b.t:ℝ)≤(10+5*(d:ℝ))*(1+n):=by
      have he: (b.t:ℝ)≤10*n+5*d:=by exact_mod_cast hh
      linarith only [he,mul_nonneg (Nat.cast_nonneg d: (0:ℝ)≤ d) (Nat.cast_nonneg n)]
    exact (ziz hr ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (zbp _) (by positivity)))
  have he : ¬zn b:=fun hb => by have:=hb.2; omega
  have ht: (b.t:ℝ)≤ toll b:=by
    rw [toll,if_neg he]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (zM _).le)
  have hu:1+((b.r+n:ℕ):ℝ)≤3*b.t:=by exact_mod_cast (show 1+(b.r+n)≤3*b.t by omega)
  linarith only [zeV (b.r+n),hu,ht,sq_nonneg (age n),
    mul_le_mul_of_nonneg_right (zdg d) (zaX b)]
end za.Raw
end
noncomputable section
namespace za.Raw
open za.Full za.zd za.zf Real
variable {m d n:ℕ} {v w:Ring3 m} {s:Trail m} {l:List Step} {e c:zb}
lemma Trace.potential (hd:0< d) (h:Trace d l v s w) (he:Last d w e) :
    age (flat s++e).sum^2≤ coeff d*total d s e:=by
  induction h with
  | nil =>
    simp only [zgg,List.nil_append,total,zgm,zero_add]
    have h₁: (1:ℝ)≤ width d e:=by exact_mod_cast he.positive hd
    have h₂: (e.sum:ℝ)≤ width d e:=by exact_mod_cast he.fit.bound
    linarith only [h₁,h₂,zeV e.sum,
      mul_le_mul_of_nonneg_right (zdg d) (Nat.cast_nonneg (width d e))]
  | @cons l a s w ha _ ht ih =>
    have hg:=zcD ha.motion.hits (ha.demand (ht.ending he))
    rw [zaA,List.append_assoc,List.sum_append,← ha.rank]
    unfold total at *
    rw [zaC]
    exact hg.trans (by linarith only [ih he])
lemma Trace.time (h:Trace d l v s w) (he:Last d w e) :
    (width d (flat s++e):ℝ)≤(1+d+2*((flat s++e).sum:ℝ))*total d s e:=by
  induction h with
  | nil =>
    simp only [zgg,List.nil_append,total,zgm,zero_add]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by
      linarith only [Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) e.sum])
  | @cons l a s w ha _ ht ih =>
    have hg:=ha.demand (ht.ending he)
    have hp: (a.b.t:ℝ)≤ d+2*((a.b.r:ℝ)+(flat s++e).sum):=by
      exact_mod_cast (show a.b.t≤ d+2*(a.b.r+(flat s++e).sum) by omega)
    rw [zaA,List.append_assoc,List.sum_append,zan,← ha.time,← ha.rank]
    simp only [Nat.cast_add]
    have h₁:=mul_le_mul_of_nonneg_left (zeJ a.b)
      (show 0≤1+(d:ℝ)+2*((a.b.r:ℝ)+(flat s++e).sum) by positivity)
    have h₂:=mul_nonneg (Nat.cast_nonneg (α:=ℝ) a.b.r) (zbq d s e)
    have h₃:=ih he
    unfold total at *
    rw [zaC]
    linarith only [h₁,h₂,h₃,hp]
def lengthLog (d:ℕ) (c:zb):ℝ:=log (4+(c.sum:ℝ)+width d c)
def zW (d:ℕ):ℝ:=3*(4+coeff d+log (8+(d:ℝ))^2)
lemma zca (d:ℕ):0< zW d:=by
  unfold zW
  linarith only [zdg d,sq_nonneg (log (8+(d:ℝ)))]
lemma zgI (d:ℕ) (c:zb):0< lengthLog d c :=
  log_pos (by linarith only [Nat.cast_nonneg (α:=ℝ) c.sum,
    Nat.cast_nonneg (α:=ℝ) (width d c)])
lemma zs.length (hd:0< d) (h:zs d v s e w) :
    lengthLog d (flat s++e)^2≤ zW d*total d s e:=by
  let c:=flat s++e
  let q:=total d s e
  have hq:1≤ q:=h.positive hd
  have hp:0< q:=zero_lt_one.trans_le hq
  have hu:4+(c.sum:ℝ)+width d c≤(8+d)*(1+(c.sum:ℝ))*q:=by
    have hh: (width d c:ℝ)≤(1+d+2*(c.sum:ℝ))*q:=h.trace.time h.last
    have ht:=mul_le_mul_of_nonneg_left hq (show 0≤4+(c.sum:ℝ) by positivity)
    linarith only [hh,ht,show 0≤(d:ℝ)*c.sum*q by positivity,
      show 0≤(c.sum:ℝ)*q by positivity,hp]
  have he:lengthLog d c≤ log (8+(d:ℝ))+age c.sum+(1+log q):=by
    have hh:=log_le_log (by positivity) hu
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at hh
    unfold lengthLog age
    linarith only [hh]
  have hs:=pow_le_pow_left₀ (zgI ..).le he 2
  have h₁:age c.sum^2≤ coeff d*q:=h.trace.potential hd h.last
  have h₂:=zcs hq
  have h₃:=mul_le_mul_of_nonneg_left hq (sq_nonneg (log (8+(d:ℝ))))
  change lengthLog d c^2≤ zW d*q
  unfold zW
  linarith only [hs,h₁,h₂,h₃,sq_nonneg (log (8+(d:ℝ))-age c.sum),
    sq_nonneg (log (8+(d:ℝ))-(1+log q)),sq_nonneg (age c.sum-(1+log q))]
end za.Raw
end
noncomputable section
namespace za.Raw
open za.Full za.zd Real
def zz:ℝ:=1/262144
def zO (k:ℕ):=2^(64*2^k)
structure zI (d k:ℕ):Prop where
  tiny:Tiny d (zO k)
  exactFour:4∣ d
  entropy:log (d+1:ℝ)≤ slope*d
  fitsScale:d≤2^(2^k)
  error:48*33280/(2:ℝ)^k≤ zz/8
variable {d k:ℕ} {b:Step}
lemma zep:0< zz:=by norm_num [zz]
lemma zI.pos (h:zI d k):0< d :=
  lt_of_lt_of_le (by decide) h.tiny.wide
lemma zI.wide (h:zI d k):8*d≤ zO k:=by
  have hk:0<(2:ℕ)^k:=by positivity
  calc
    8*d≤8*2^(2^k):=Nat.mul_le_mul_left 8 h.fitsScale
    _=2^(3+2^k):=by rw [pow_add]; rfl
    _≤_:=pow_le_pow_right₀ (by decide) (by omega:3+2^k≤64*2^k)
lemma zci:Eligible k b↔ zO k≤ b.t:=by
  by_cases he:b.t=0
  · simp only [Eligible,ht,he,Nat.log_zero_right]
    exact iff_of_false (not_le.mpr (by positivity))
      (not_le.mpr (by unfold zO; positivity))
  exact (Nat.le_log_iff_pow_le (by decide:1<(2:ℕ)) he)
lemma zkQ:log (((2^60:ℕ):ℝ)+1)≤ slope*((2^60:ℕ):ℝ):=by
  have ht:=log_le_log (by positivity: (0:ℝ)<((2^60:ℕ):ℝ)+1)
    (by norm_num: ((2^60:ℕ):ℝ)+1≤2^61)
  rw [log_pow] at ht
  have hs:1/4≤ log (4/3):=by
    have hh:=log_le_sub_one_of_pos (by norm_num: (0:ℝ)<(4/3)⁻¹)
    rw [log_inv] at hh
    linarith only [hh]
  unfold slope
  norm_num at ht ⊢
  linarith only [ht,hs,log_le_sub_one_of_pos (by norm_num: (0:ℝ)<2)]
lemma zrg (k:ℕ) :
    log (zO k:ℝ)≤64*(2:ℝ)^k:=by
  unfold zO
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  push_cast
  exact mul_le_of_le_one_right (by positivity)
    (by linarith only [log_le_sub_one_of_pos (by norm_num: (0:ℝ)<2)])
lemma zqn (d k:ℕ) (hd:1024≤ d) (h₁:64*(2:ℝ)^k≤ d/64)
    (h₂:4∣ d) (h₃:log (d+1:ℝ)≤ slope*d) (h₄:d≤2^(2^k))
    (h₅:48*33280/(2:ℝ)^k≤ zz/8):zI d k :=
  ⟨⟨hd,pow_pos (by decide:0<(2:ℕ)) _,(zrg k).trans h₁⟩,
    h₂,h₃,h₄,h₅⟩
lemma zqo (k a:ℕ) (ha:10≤ a) (hb:a≤2^k)
    (h₁:64*(2:ℝ)^k≤((2^a:ℕ):ℝ)/64) (h₃:log (((2^a:ℕ):ℝ)+1)≤ slope*((2^a:ℕ):ℝ))
    (h₅:48*33280/(2:ℝ)^k≤ zz/8):zI (2^a) k :=
  zqn _ _ (pow_le_pow_right₀ (by decide:1≤(2:ℕ)) ha) h₁
    (pow_dvd_pow 2 (by omega:2≤ a)) h₃ (pow_le_pow_right₀ (by decide) hb) h₅
end za.Raw
end
noncomputable section
namespace za.Raw
open za.Full za.zd Real
open scoped Classical
variable {m d k:ℕ} {s:Trail m} {e:zb} {l:List Step} {v w:Ring3 m}
def extra (k:ℕ) (a:zr m):ℝ:=if Eligible k a.b then a.fee else 0
lemma zer (P:Prop) [Decidable P] (t:ℕ):0≤ rowFee P t:=by
  unfold rowFee
  split
  · exact le_rfl
  exact mul_nonneg (by norm_num) (zM _).le
lemma Trace.zld (h:Trace d l v s w):∀ a∈ s,0≤ a.fee:=by
  induction h with
  | nil => simp
  | cons _ he _ ih =>
    rw [List.forall_mem_cons]
    exact ⟨by rw [he]; exact zer ..,ih⟩
lemma Trace.zfZ (h:Trace d l v s w) (k:ℕ) :
    ∀ a∈ s,0≤ extra k a:=by
  intro a ha
  unfold extra
  split
  · exact h.zld a ha
  · exact le_rfl
lemma Trace.exceptions (h:Trace d l v s w) (k:ℕ) :
    mass (extra k) s+48*zas k l≤48*zas k (revs s ++ l):=by
  induction h with
  | nil => simp
  | @cons l a s w ha hf ht ih =>
    rw [zq,zcI,List.append_assoc,List.singleton_append]
    refine le_trans ?_ ih
    rw [zas,extra,hf,rowFee]
    by_cases he:Eligible k a.b
    · by_cases hh:Lit a.b l
      · simp [he,hh]
      simp only [he,hh,not_false_eq_true,and_self,↓reduceIte]
      linarith only [zix (show 1≤ za.Full.ht a.b from
        (by norm_num:1≤64).trans he.lower)]
    simp [he]
lemma znI {c:zb} (e:zb) :
    1+(Nat.log 2 (width d c):ℝ)≤3*lengthLog d (c++e):=by
  let t:=width d c
  have h₁:=log_le_log (by positivity: (0:ℝ)<2^(Nat.log 2 t))
    (show (2:ℝ)^(Nat.log 2 t)≤4+((c++e).sum:ℝ)+width d (c++e) by
      have he:=Nat.pow_log_le_add_one 2 t
      have ht: (2:ℝ)^(Nat.log 2 t)≤(t:ℝ)+1:=by exact_mod_cast he
      rw [zan,Nat.cast_add]
      unfold t at *
      linarith only [ht,Nat.cast_nonneg (α:=ℝ) (width d e),Nat.cast_nonneg (α:=ℝ) (c++e).sum])
  rw [log_pow] at h₁
  have h₂:log ((2:ℝ)^2)≤ lengthLog d (c++e):=log_le_log (by norm_num)
    (by linarith only [Nat.cast_nonneg (α:=ℝ) (width d (c++e)),Nat.cast_nonneg (α:=ℝ) (c++e).sum])
  rw [log_pow] at h₂
  push_cast at h₂
  unfold lengthLog at *
  unfold t at *
  linarith only [h₁,h₂,zaF,
    mul_le_mul_of_nonneg_left zaF (Nat.cast_nonneg (Nat.log 2 (width d c)))]
lemma zs.exceptions (h:zs d v s e w) (k:ℕ) :
    mass (extra k) s≤2400000*lengthLog d (flat s++e)+48*33280/(2:ℝ)^k*total d s e:=by
  have he:=h.trace.exceptions k
  rw [zas,List.append_nil,mul_zero,add_zero] at he
  have hh:=zkT k (revs s)
  rw [h.trace.zkI] at hh
  have ht:zD (revs s)≤ total d s e:=le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hu:=mul_le_mul_of_nonneg_left ht (show (0:ℝ)≤48*33280/2^k by positivity)
  simp only [div_eq_mul_inv] at hh hu ⊢
  linarith only [he,hh,hu,znI (d:=d) (c:=flat s) e,zgI d (flat s++e)]
def entryCost (d:ℕ) (η:ℝ):=(2400000:ℝ)^2*zW d/η
lemma zs.zhS (hd:0< d) (h:zs d v s e w)
    {η:ℝ} (hη:0<η) (he:48*33280/(2:ℝ)^k≤η/2) :
    mass (extra k) s≤ entryCost d η+η*total d s e:=by
  have h₁:=mul_le_mul_of_nonneg_right he (zbq d s e)
  let L:=lengthLog d (flat s++e)
  have h₂:2400000*L≤ entryCost d η+(η/2)*total d s e:=by
    apply le_of_mul_le_mul_right _ hη
    unfold entryCost
    rw [add_mul,div_mul_cancel₀ _ hη.ne']
    have hc:=zca d
    have hh:L^2≤ zW d*total d s e:=h.length hd
    have hp:=sq_nonneg (η*L-2400000*zW d)
    apply le_of_mul_le_mul_right _ hc
    linarith only [hp,mul_le_mul_of_nonneg_left hh (sq_nonneg η),
      sq_nonneg ((2400000:ℝ)*zW d)]
  unfold L at h₂
  linarith only [h.exceptions k,h₁,h₂]
end za.Raw
end
noncomputable section
namespace za.Raw
open za.Full za.zd Real
open scoped Classical
variable {m d k:ℕ} {a:zr m} {b:Step} {l:List Step} {y:ℝ}
def zcv (d k:ℕ) (a:zr m):Prop :=¬Eligible k a.b∧ mixed d a.c
def point (d k:ℕ) (a:zr m):ℝ:=if zcv d k a then 1 else 0
def rowCharge (d k:ℕ) (a:zr m) :=
  4*d*point d k a+extra k a-zz*toll a.b
def scarceRow (m d k:ℕ):Class m:=fun c v z =>
  ∃ a:zr m,c= a.c∧ v= a.v∧ Checked d a∧ z= rowCharge d k a ∧
    ∃ l y,a.fee= rowFee (Lit a.b l) a.b.t∧ Tape d (zg d a.v) l y
def scarce (m d k:ℕ):=cat d (star d (scarceRow m d k)) (zam m d)
lemma zdZ (d k:ℕ) (a:zr m):0≤ point d k a:=by
  unfold point
  split <;> norm_num
lemma zpy (h:0< b.t):zz*toll b≤(b.t:ℝ)/128:=by
  have hn: (1:ℝ)≤ b.t:=by exact_mod_cast h
  have he:=zcY b.t
  unfold zz toll age at *
  split <;> linarith only [he,hn]
lemma zpA (h:zI d k) (ht : ¬ Eligible k b)
    (hr:zn b∨ b.t≤8*d):zz*toll b≤(d:ℝ)/16:=by
  have hl:b.t< zO k:=lt_of_not_ge (mt zci.mpr ht)
  have hh:=log_le_log (by positivity: (0:ℝ)<1+b.t)
    (by exact_mod_cast (show 1+b.t≤ zO k by omega):1+(b.t:ℝ)≤ zO k)
  have hu:=hh.trans h.tiny.log
  have hd: (1024:ℝ)≤ d:=by exact_mod_cast h.tiny.wide
  unfold zz toll
  split
  · linarith only [hu,hd]
  next he =>
    have hb: (b.t:ℝ)≤8*d:=by exact_mod_cast hr.resolve_left he
    linarith only [hu,hd,hb]
lemma zpz (hr:zn b):zz*toll b≤ age b.t/256:=by
  have h:=zM b.t
  rw [toll,if_pos hr]
  unfold zz age at *
  linarith only [h]
lemma zqc (h:zI d k) (c:zb) (v:Ring3 m) (z:ℝ)
    (hh:scarceRow m d k c v z) :
    ((unmarked m d (zO k) c v z∨ recorded m d (zO k) c v z) ∨
      aberrant m d c v z) ∨
      (∃ y,longRow m d k c v y∧ y≤ z):=by
  obtain ⟨a,rfl,rfl,ha,rfl,l,y,hf,hs⟩:=hh
  by_cases he : ¬zn a.b∧8*d≤ a.b.t
  · left; right
    refine ⟨ha.fit,ha.canon.toOpenRun,ha.time ▸ he.2,?_,?_⟩
    · unfold off
      rw [← ha.time,← ha.rank]
      have hh:=he.1
      unfold zn at hh
      omega
    · have hx:0≤ extra k a:=by
        rw [extra,hf]; split
        · exact zer ..
        · exact le_rfl
      have hn:=mul_nonneg (show (0:ℝ)≤4*d by positivity) (zdZ d k a)
      rw [rowCharge,← ha.time]
      linarith only [hx,hn,zpy (h.pos.trans_le ha.motion.wide)]
  by_cases hel:Eligible k a.b
  · right
    have hw:=h.wide.trans (zci.mp hel)
    have hr:zn a.b:=by_contra fun hr => he ⟨hr,hw⟩
    refine ⟨_,zgQ _ _ _ _ _ ha.fit ha.canon.toOpenRun ha.time ha.rank hel hr hw
      ha.motion hs,?_⟩
    rw [rowCharge,extra,if_pos hel,hf]
    linarith only [zpz hr,mul_nonneg (show (0:ℝ)≤4*d by positivity)
      (zdZ d k a)]
  have ht:width d a.c< zO k:=by rw [← ha.time]; exact lt_of_not_ge (mt zci.mpr hel)
  have hg:zn a.b∨ a.b.t≤8*d:=by
    by_cases hr:zn a.b
    · exact Or.inl hr
    · exact Or.inr (le_of_not_ge (fun hw => he ⟨hr,hw⟩))
  have hr:=zpA h hel hg
  left; left
  rw [rowCharge,extra,if_neg hel]
  by_cases hc:mixed d a.c
  · right
    refine ⟨ha.fit,ha.canon.toOpenRun,ht,?_⟩
    rw [point,if_pos (show zcv d k a from ⟨hel,hc⟩)]
    linarith only [hr,Nat.cast_nonneg (α:=ℝ) d]
  · left
    exact ⟨ha.fit,ha.canon.toOpenRun,ht,hc,by
      linarith only [hr,mul_nonneg (show (0:ℝ)≤4*d by positivity) (zdZ d k a)]⟩
lemma zqb (h:zI d k) (m:ℕ) :
    Bound d 0 (scarce m d k) (2*2^d):=by
  let A:Class m:=fun c v z => unmarked m d (zO k) c v z∨ recorded m d (zO k) c v z
  let B:Class m:=fun c v z => A c v z∨ aberrant m d c v z
  let C:Class m:=fun c v z => ∃ y,longRow m d k c v y∧ y≤ z
  have ha:=(zrE h.tiny m).union (zpv h.tiny m) (R:=A) (fun _ _ _ h => h)
  have hb:=ha.union (zis h.tiny.wide m) (R:=B) (fun _ _ _ h => h)
  have hc:=(zdK h.pos h.exactFour h.fitsScale m).include le_rfl (Q:=C)
    (fun _ _ _ h => h)
  have he:=(hb.union hc (R:=scarceRow m d k) (zqc h)).weaken (by norm_num :
    1/16+1/16+1/16+1/8≤(1:ℝ)/2)
  exact he.starBound.append (zic h.tiny.wide m)
end za.Raw
end
noncomputable section
namespace za.Raw
open za.Full za.zd Real
open scoped Classical
variable {d k m:ℕ} {g:ℝ} {v w:Ring3 m} {l:List Step}
  {s:Trail m} {e:zb} {a:zr m}
lemma zjy (d k:ℕ) (s:Trail m) :
    mass (rowCharge d k) s =
      4*d*mass (point d k) s+mass (extra k) s-zz*fuel s:=by
  induction s with
  | nil => simp
  | cons a s ih => rw [zq,ih,zaC,zq,zq,rowCharge]; ring
lemma Trace.paid (h:Trace d l v s w) (k:ℕ) {y:ℝ}
    (hy:Tape d (zg d v) l y) :
    star d (scarceRow m d k) (flat s) v (mass (rowCharge d k) s):=by
  induction h with
  | nil => exact zcO ..
  | @cons l a s w ha hf ht ih =>
    exact zeD ⟨a,rfl,rfl,ha,rfl,l,y,hf,hy⟩ (ih (.cons ha.motion hy))
lemma Checked.zcv (h:Checked d a) (hg:zax d g) (k:ℕ) :
    ze d a.c a.v≤ exp (-g*point d k a):=by
  unfold point
  split
  next hh => rw [mul_one]; exact znl hg hh.2 h.canon
  next => rw [mul_zero,exp_zero]; exact (zU ..).2
lemma Trace.saving (h:Trace d l v s w) (hg:zax d g) (k:ℕ) (e:zb) :
    ze d (flat s++e) v≤ exp (-g*mass (point d k) s):=by
  induction h with
  | nil =>
    rw [zbD,mul_zero,exp_zero]
    exact (zU ..).2
  | cons ha _ _ ih =>
    rw [zaA,List.append_assoc,zga,zq,mul_add,exp_add]
    exact mul_le_mul (ha.zcv hg k) ih (zU ..).1 (exp_pos _).le
def fraction (d:ℕ):=zz/(16*d)
def rebate (d:ℕ) (g:ℝ):=(1-power)*g*fraction d
def fixedCost (d:ℕ):=entryCost d (zz/4)
lemma zlA (hd:0< d):0< fraction d:=div_pos zep (by positivity)
lemma zhu (hd:0< d) (hg:0< g):0< rebate d g :=
  mul_pos (mul_pos (sub_pos.mpr zcE) hg) (zlA hd)
lemma zs.scarce (h:zs d v s e w) (hd:zI d k)
    (hp:mass (point d k) s≤ fraction d*total d s e) :
    ∃ z,za.Raw.scarce m d k (flat s++e) v z∧ z≤ fixedCost d-zz/2*total d s e:=by
  have ha:=h.trace.paid k (.nil _)
  have ht:zam m d e w (-zz*width d e) :=
    ⟨h.last.fit,h.last.openRun,h.last.ending,by
      unfold zz; linarith only [Nat.cast_nonneg (α:=ℝ) (width d e)]⟩
  refine ⟨_,⟨flat s,e,_,_,rfl,rfl,ha,by rw [h.trace.exit]; exact ht⟩,?_⟩
  have hx:=h.zhS hd.pos (η:=zz/4) (div_pos zep (by norm_num))
    (hd.error.trans_eq (by ring))
  have hh:=mul_le_mul_of_nonneg_left hp (show (0:ℝ)≤4*d by positivity)
  rw [← mul_assoc,fraction,show (4:ℝ)*d*(zz/(16*d))= zz/4 by
    have:=hd.pos
    field_simp
    ring] at hh
  rw [zjy]
  unfold fixedCost total at *
  linarith only [hx,hh]
lemma zs.rebate (h:zs d v s e w) (hg:0< g) (hp:zax d g)
    (hm:fraction d*total d s e≤ mass (point d k) s) :
    ze d (flat s++e) v ≤
      ze d (flat s++e) v^power*exp (-za.Raw.rebate d g*total d s e):=by
  let q:=ze d (flat s++e) v
  have hq:0≤ q:=(zU ..).1
  have ha:0<1-power:=sub_pos.mpr zcE
  have hx:q≤ exp (-g*mass (point d k) s):=h.trace.saving hp _ _
  have he:q^(1-power)≤ exp (-za.Raw.rebate d g*total d s e):=by
    refine (rpow_le_rpow hq hx ha.le).trans ?_
    rw [← exp_mul,exp_le_exp,za.Raw.rebate]
    linarith only [mul_le_mul_of_nonneg_left hm (mul_pos ha hg).le]
  have ht:q^power*q^(1-power)= q:=by
    rw [← rpow_add' hq (by ring_nf; norm_num),show power+(1-power)=1 by ring,rpow_one]
  exact ht.ge.trans (mul_le_mul_of_nonneg_left he (rpow_nonneg hq _))
end za.Raw
end
noncomputable section
namespace za.Raw
open za.Full za.zf Finset Real
open scoped Classical
structure Tokens {α:Type} (w:α→ℝ) (M:ℝ):Prop where
  nonneg:0≤ M
  test:∀ I:Finset α,∑ a∈ I,exp (-w a)≤ M
variable {α β:Type} {u:α→ℝ} {v:β→ℝ} {M N:ℝ}
lemma Tokens.weaken (h:Tokens u M) (he:M≤ N):Tokens u N :=
  ⟨h.nonneg.trans he,fun I => (h.test I).trans he⟩
lemma Tokens.map (h:Tokens u M) {f:β→α} (hf:Function.Injective f)
    (he:∀ b,u (f b)≤ v b):Tokens v M:=by
  refine ⟨h.nonneg,fun I => ?_⟩
  have ht:=h.test (I.image f)
  rw [sum_image hf.injOn] at ht
  exact (sum_le_sum (fun b _ => exp_le_exp.mpr (neg_le_neg (he b)))).trans ht
lemma Tokens.raise (h:Tokens u M) (x:ℝ):Tokens (fun a => x+u a) (exp (-x)*M):=by
  refine ⟨mul_nonneg (exp_pos _).le h.nonneg,fun I => ?_⟩
  simp only [neg_add,exp_add,← mul_sum]
  exact mul_le_mul_of_nonneg_left (h.test I) (exp_pos _).le
lemma zie (u:α→ℝ) (v:β→ℝ) (I:Finset α) (J:Finset β) :
    (∑ p∈ I ×ˢ J,exp (-(u p.1+v p.2))) =
      (∑ a∈ I,exp (-u a))*(∑ b∈ J,exp (-v b)):=by
  simp only [sum_product,neg_add,exp_add,← mul_sum,← sum_mul]
lemma Tokens.pair (h:Tokens u M) (k:Tokens v N) :
    Tokens (fun p:α × β => u p.1+v p.2) (M*N):=by
  refine ⟨mul_nonneg h.nonneg k.nonneg,fun I => ?_⟩
  have he:I ⊆ (I.image Prod.fst) ×ˢ (I.image Prod.snd):=fun p hp =>
    mem_product.mpr ⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩
  refine (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => (exp_pos _).le)).trans ?_
  rw [zie]
  exact mul_le_mul (h.test _) (k.test _) (sum_nonneg (fun _ _ => (exp_pos _).le)) h.nonneg
lemma Tokens.lists (h:Tokens u (1/2)):Tokens (mass u) 2:=by
  refine ⟨by norm_num,fun I => ?_⟩
  suffices H:∀ n:ℕ,∀ J:Finset (List α),(∀ s∈ J,s.length≤ n) →
      ∑ s∈ J,exp (-mass u s)≤2 from H (I.sup List.length) I (fun _ hs => le_sup hs)
  intro n
  induction n with
  | zero =>
    intro J hj
    have he:J ⊆ {[]}:=fun s hs => mem_singleton.mpr
      (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hj s hs)))
    exact (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => (exp_pos _).le)).trans (by norm_num)
  | succ n ih =>
    intro J hj
    let A:=J.biUnion (fun s => s.toFinset)
    let B:=J.image List.tail
    have hb:∀ s∈ B,s.length≤ n:=by
      intro s hs
      obtain ⟨r,hr,rfl⟩:=mem_image.mp hs
      rw [List.length_tail]
      exact Nat.sub_le_iff_le_add.mpr (hj r hr)
    let f:=fun p:α × List α => p.1::p.2
    have hf:Function.Injective f:=fun _ _ he => Prod.ext
      (List.cons.inj he).1 (List.cons.inj he).2
    have he:J ⊆ insert [] ((A ×ˢ B).image f):=by
      intro s hs
      cases s with
      | nil => exact mem_insert_self ..
      | cons a s =>
        exact mem_insert_of_mem (mem_image.mpr ⟨(a,s),mem_product.mpr
          ⟨mem_biUnion.mpr ⟨a::s,hs,List.mem_toFinset.mpr (List.mem_cons_self ..)⟩,
            mem_image.mpr ⟨a::s,hs,rfl⟩⟩,rfl⟩)
    have hn : [] ∉ (A ×ˢ B).image f:=by simp [f]
    refine (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => (exp_pos _).le)).trans ?_
    rw [sum_insert hn,sum_image hf.injOn,zbD,neg_zero,exp_zero]
    simp only [f,zq,zie]
    linarith only [mul_le_mul (h.test A) (ih B hb) (sum_nonneg (fun _ _ => (exp_pos _).le))
      (by norm_num)]
lemma zbe:Tokens label 2:=⟨by norm_num,zdA⟩
lemma zdb:Tokens (fun _:Bool => (0:ℝ)) 2 :=
  ⟨by norm_num,fun I => (sum_le_sum_of_subset_of_nonneg (subset_univ I)
    (fun _ _ _ => (exp_pos _).le)).trans (by simp)⟩
end za.Raw
end
noncomputable section
namespace za.Raw
open za.Full za.zf za.zd Finset Real
open scoped Classical
def describe (b:Step):=8+(label b.t+(label b.r+label b.c.natAbs))
lemma zde:Tokens describe (1/2):=by
  let f:=fun b:Step => (b.t,b.r,b.c.natAbs,decide (0≤ b.c))
  have hi:Function.Injective f:=by
    rintro ⟨t,r,c⟩ ⟨u,s,e⟩ h
    simp only [f,Prod.mk.injEq,decide_eq_decide] at h
    have:t= u:=h.1
    have:r= s:=h.2.1
    have:c= e:=by omega
    congr
  have h:=(zbe.pair (zbe.pair (zbe.pair zdb))).raise 8
  refine (h.map (v:=describe) hi (by intro b; simp [f,describe])).weaken ?_
  rw [show (-8:ℝ)= -4 + -4 by norm_num,exp_add]
  linarith only [mul_le_mul zab zab (exp_pos _).le (by norm_num)]
variable {m d t n:ℕ} {b:Step} {x y:ℝ}
lemma zjI (d:ℕ) {x y z:ℝ} {s:List Step}
    (h:Tape d x s y) (k:Tape d x s z):y= z:=by
  have ha:=h.identity 0
  have hb:=k.identity 0
  simp only [Int.cast_zero,add_zero] at ha hb
  exact mul_left_cancel₀ (by positivity: (3:ℝ)^(landed s)≠0) (ha.symm.trans hb)
lemma zbX (h: (3:ℝ)^b.r*2^d≤2^b.t*2^n)
    (hx : |x| ≤ 2^n) (hy : |y| ≤ 2^d)
    (he: (3:ℝ)^b.r*y=2^b.t*(x+(b.c:ℝ))) :
    |(b.c:ℝ)| ≤ 2^(n+1):=by
  have ht:=congrArg abs he
  rw [abs_mul,abs_mul,abs_of_pos (by positivity:0<(3:ℝ)^b.r),
    abs_of_pos (by positivity:0<(2:ℝ)^b.t)] at ht
  have hu : |x+(b.c:ℝ)| ≤ 2^n:=le_of_mul_le_mul_left
    (ht.ge.trans ((mul_le_mul_of_nonneg_left hy (by positivity)).trans h)) (by positivity)
  rw [pow_succ]
  have hl:=abs_sub (x+(b.c:ℝ)) x
  rw [add_sub_cancel_left] at hl
  linarith only [hl,hx,hu]
lemma zfG (hr:b.r≤ b.t) (hc : |(b.c:ℝ)| ≤ 2^(n+1)) :
    describe b≤16*age b.t+4*n:=by
  have he:1+(b.c.natAbs:ℝ)≤2^(n+2):=by
    rw [pow_succ,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    linarith only [hc,one_le_pow₀ (by norm_num: (1:ℝ)≤2) (n:=n+1)]
  have hh:=log_le_log (by positivity) he
  rw [log_pow,Nat.cast_add] at hh
  push_cast at hh
  have hg:=zcn hr
  have hl:=mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num: (0:ℝ)<2)) (show 0≤(n:ℝ)+2 by positivity)
  unfold label at hg
  unfold describe label age
  linarith only [hh,hg,hl,log_nonneg (by simp:1≤1+(b.t:ℝ))]
lemma zfH (h:Motion d x b y) (hx : |x| ≤ 2^d) (hr:zn b) :
    describe b≤16*age b.t+4*d:=by
  have he: (3:ℝ)^b.r≤2^b.t :=
    (zbo _).trans (pow_le_pow_right₀ (by norm_num) hr.2)
  exact zfG h.hits (zbX
    (mul_le_mul_of_nonneg_right he (by positivity)) hx h.small h.link)
lemma zdm (hr:b.r≤ b.t) (hx : |x| ≤ 2^d) (hy : |y| ≤ 2^d)
    (he: (3:ℝ)^b.r*y=2^b.t*(x+(b.c:ℝ))) :
    describe b≤16*age b.t+4*(d:ℝ)+4*b.t:=by
  have hu: (3:ℝ)^b.r*2^d≤2^b.t*2^(d+b.t):=by
    rw [← pow_add]
    refine (mul_le_mul_of_nonneg_right (zbo _) (by positivity:0≤(2:ℝ)^d)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hh:=zbX hu
    (hx.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..))) hy he
  exact (zfG hr hh).trans_eq (by rw [Nat.cast_add]; ring)
def zR (d:ℕ):ℝ:=40+4*d
lemma Checked.describe {a:zr m} (h:Checked d a) :
    za.Raw.describe a.b≤ zR d*toll a.b:=by
  have hx:=zbj d (a.exit d)
  have hg:=mul_le_mul_of_nonneg_left (zeJ a.b) (Nat.cast_nonneg d)
  unfold zR
  by_cases hr:zn a.b
  · linarith only [zfH h.motion hx hr,hg,zbp a.b,zaX a.b]
  have he:=zdm h.motion.hits hx h.motion.small h.motion.link
  have ht: (a.b.t:ℝ)≤ toll a.b:=by
    rw [toll,if_neg hr]
    exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (zM _).le)
  linarith only [he,ht,hg,zbp a.b,zaX a.b]
end za.Raw
end
noncomputable section
namespace za.Raw
open za.Full za.zd Finset Real
open scoped Classical
abbrev Ticket:=Step × List Step
def ink (u:Ticket):=describe u.1+mass describe u.2
def spells {m:ℕ} (d:ℕ) (v:Ring3 m) (u:Ticket):Prop :=
  ∃ w:Ring3 m,(3:ℝ)^u.1.r*zg d w=2^u.1.t*(0+(u.1.c:ℝ)) ∧
    Tape d (zg d w) u.2 (zg d v)
variable {m d:ℕ} {v w:Ring3 m} {s:Trail m} {e:zb} {l:List Step}
lemma zmk:Tokens ink 1 :=
  (zde.pair zde.lists).weaken (by norm_num)
lemma zqJ {u:Ticket} (hv:spells d v u) (hw:spells d w u):v= w:=by
  obtain ⟨x,hx,ht⟩:=hv
  obtain ⟨y,hy,hu⟩:=hw
  have hh:=mul_left_cancel₀ (by positivity: (3:ℝ)^u.1.r≠0) (hx.trans hy.symm)
  rw [hh] at ht
  exact zhF d m (zjI d ht hu)
lemma Trace.ink (h:Trace d l v s w) :
    mass describe (revs s)≤ zR d*fuel s:=by
  induction h with
  | nil => simp
  | cons ha _ _ ih =>
    rw [zcI,zF,zq,zbD,add_zero,zaC,mul_add,add_comm]
    exact add_le_add ha.describe ih
lemma Last.label (hd:0< d) (h:Last d w e) :
    ∃ b:Step,(3:ℝ)^b.r*zg d w=2^b.t*(0+(b.c:ℝ)) ∧
      describe b≤ zR d*width d e:=by
  obtain ⟨k,hk⟩:=mesh h.openRun.pos h.openRun.divides e.sum
  rw [show za.Prefix.advance (width d e) e.sum w=0 from h.ending,zg,zbY,
    mul_zero] at hk
  let b:Step:=⟨width d e,e.sum,k⟩
  have he: (3:ℝ)^b.r*zg d w=2^b.t*(0+(b.c:ℝ)):=by
    change (3:ℝ)^e.sum*(2^d*zk w)=2^(width d e)*(0+(k:ℝ))
    rw [← hk,spread]
    field_simp
  have hh:=zdm (b:=b) h.fit.bound
    (by rw [abs_zero]; positivity : |(0:ℝ)| ≤ 2^d) (zbj ..) he
  have ht: (1:ℝ)≤ b.t:=by exact_mod_cast h.positive hd
  refine ⟨b,he,?_⟩
  change describe b≤ zR d*b.t
  unfold zR
  linarith only [hh,zcY b.t,ht,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d)]
lemma zs.zrh (hd:0< d) (h:zs d v s e w) :
    ∃ u,spells d v u∧ ink u≤ zR d*total d s e:=by
  obtain ⟨b,hb,hu⟩:=h.last.label hd
  refine ⟨(b,revs s),⟨w,hb,h.tape⟩,?_⟩
  rw [ink,total,mul_add,add_comm]
  exact add_le_add h.trace.ink hu
lemma znH (d:ℕ):0< zR d:=by unfold zR; positivity
lemma zlC (hd:0< d) (V:Finset (Ring3 m)) (R:ℝ)
    (hv:∀ v∈ V,∃ s e w,zs d v s e w∧ total d s e≤ R) :
    (V.card:ℝ)≤ exp (zR d*R):=by
  have hp (v) (hh:v∈ V):∃ u,spells d v u∧ ink u≤ zR d*R:=by
    obtain ⟨s,e,w,h,hr⟩:=hv v hh
    obtain ⟨u,hu,he⟩:=h.zrh hd
    exact ⟨u,hu,he.trans (mul_le_mul_of_nonneg_left hr (znH d).le)⟩
  have:Nonempty Ticket:=⟨⟨0,0,0⟩,[]⟩
  choose! f hf using hp
  have hi:Set.InjOn f ↑V:=by
    intro u hu v hv he
    exact zqJ (hf u hu).1 (by rw [he]; exact (hf v hv).1)
  have h:=zmk.test (V.image f)
  rw [sum_image hi] at h
  have he:=(sum_le_sum (fun v hh => exp_le_exp.mpr (neg_le_neg (hf v hh).2))).trans h
  rw [sum_const,nsmul_eq_mul,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)] at he
  exact he
end za.Raw
end
noncomputable section
namespace za.Prefix
def onGrid (t r:ℕ) (w y:ℝ):Prop :=
  ∃ k:ℤ,3^r*y-2^t*w= k
structure Row where
  time:ℕ
  count:ℕ
  offset:ℝ
def totalTime (rows:List Row):=(rows.map Row.time).sum
def totalCount (rows:List Row):=(rows.map Row.count).sum
def run:List Row→ℝ→ℝ
  | [],x => x
  | a :: rows,x => run rows (3^a.count/2^a.time*x+a.offset)
lemma zaY (rows:List Row) (x y:ℝ) :
    2^totalTime rows*(run rows x-run rows y)=3^totalCount rows*(x-y):=by
  induction rows generalizing x y with
  | nil => simp [totalTime,totalCount,run]
  | cons a rows ih =>
    have ht:totalTime (a::rows)= a.time+totalTime rows:=by
      simp [totalTime]
    have hr:totalCount (a::rows)= a.count+totalCount rows:=by
      simp [totalCount]
    rw [ht,hr,pow_add (2:ℝ),pow_add (3:ℝ),run,run,mul_assoc,ih]
    field_simp
    ring
def leftEntry (t r:ℕ) (rows:List Row) (base e:ℝ):ℝ :=
  run rows (3^r/2^t*e+base)
lemma zrv (t r:ℕ) (rows:List Row) (base e:ℝ) :
    2^(t+totalTime rows) *
      (leftEntry t r rows base e-run rows base) =
    3^(r+totalCount rows)*e:=by
  rw [leftEntry,pow_add (2:ℝ),pow_add (3:ℝ),mul_assoc,zaY]
  field_simp
  ring
lemma window (t r R:ℕ) (rows:List Row) (base e:ℝ)
    (he : |e| < 3/4)
    (hc:2*3^(r+totalCount rows+R)≤2^(t+totalTime rows)) :
    |(3:ℝ)^R*(leftEntry t r rows base e-run rows base)| < 3/8:=by
  have hb:2*(3:ℝ)^(r+totalCount rows+R)≤2^(t+totalTime rows):=by
    exact_mod_cast hc
  have h:=congrArg abs (zrv t r rows base e)
  rw [abs_mul,abs_mul,abs_of_pos (by positivity: (0:ℝ)<2^(t+totalTime rows)),
      abs_of_pos (by positivity: (0:ℝ)<3^(r+totalCount rows))] at h
  rw [abs_mul,abs_of_pos (by positivity: (0:ℝ)<3^R)]
  apply lt_of_mul_lt_mul_left _ (by positivity: (0:ℝ)≤2^(t+totalTime rows))
  rw [mul_left_comm,h]
  have he':=mul_lt_mul_of_pos_left he (by positivity: (0:ℝ)<3^(r+totalCount rows+R))
  rw [pow_add (3:ℝ) (r+totalCount rows) R] at he' hb
  linarith only [he',hb]
lemma zdv {T R:ℕ} {w y y' b:ℝ}
    (h:onGrid T R w y) (h':onGrid T R w y')
    (hy : |(3:ℝ)^R*(y-b)| < 3/8) (hy' : |(3:ℝ)^R*(y'-b)| < 3/8) :
    y= y':=by
  obtain ⟨k,hk⟩:=h
  obtain ⟨l,hl⟩:=h'
  have he: ((k-l:ℤ):ℝ)=3^R*(y-b)-3^R*(y'-b):=by
    rw [Int.cast_sub,← hk,← hl]
    ring
  have hk' : |((k-l:ℤ):ℝ)| < 1:=by
    rw [he]
    exact (abs_sub _ _).trans_lt (by linarith only [hy,hy'])
  have hh:k-l=0:=by
    by_contra h0
    have ha: (1:ℝ) ≤ |((k-l:ℤ):ℝ)| :=by exact_mod_cast Int.one_le_abs h0
    exact (not_le.mpr hk') ha
  rw [Int.eq_of_sub_eq_zero hh] at hk
  exact mul_left_cancel₀ (by positivity: (3:ℝ)^R≠0)
    (by linarith only [hk,hl])
end za.Prefix
end
noncomputable section
namespace za.Scan
open za.zd za.Raw Finset Real
open za.Prefix (onGrid Row totalTime totalCount run leftEntry window zdv)
open scoped Classical
variable {m d t r:ℕ} {v w:Ring3 m} {c:zb}
lemma znY (t r:ℕ) (v:Ring3 m) :
    onGrid t r (zk (za.Prefix.advance t r v)) (zk v):=by
  let w:=za.Prefix.advance t r v
  have hh: ((3^m:ℕ):ℤ)∣3^r*v.valMinAbs-2^t*w.valMinAbs:=by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr (zC t r v).symm
  obtain ⟨k,hk⟩:=hh
  have he: (3:ℝ)^r*(v.valMinAbs:ℝ)-2^t*(w.valMinAbs:ℝ)=3^m*(k:ℝ):=by
    exact_mod_cast hk
  exact ⟨k,by
    change (3:ℝ)^r*((v.valMinAbs:ℝ)/3^m)-2^t*((w.valMinAbs:ℝ)/3^m)= k
    field_simp
    exact he⟩
lemma zea (d:ℕ) (c:zb) (v:Ring3 m) :
    onGrid (width d c) c.sum (zk (post d c v)) (zk v):=znY ..
lemma ziA (V:Finset (Ring3 m)) (hw:∀ v∈ V,post d c v= w) :
    (V.card:ℝ)≤1+3^c.sum:=by
  apply zdN V (x:=(2:ℝ)^width d c*zk w) (by positivity)
  intro v hv
  obtain ⟨k,hk⟩:=zea d c v
  rw [hw v hv] at hk
  exact ⟨k,by linarith only [hk]⟩
def line (d:ℕ) (c:zb) (v:Ring3 m) (offset:ℝ):Prop :=
  zk (post d c v)=3^c.sum/2^width d c*zk v+offset
def matchRow (m d:ℕ) (a:Row):Class m:=fun c v z =>
  fits d c∧ width d c= a.time∧ c.sum= a.count∧ line d c v a.offset∧ z=0
def shape (m d:ℕ):List Row→ Class m
  | [] => emptyClass m
  | a::s => cat d (matchRow m d a) (shape m d s)
lemma zqq {s:List Row} {z:ℝ} (h:shape m d s c v z) :
    width d c= totalTime s∧ c.sum= totalCount s ∧
    zk (post d c v)= run s (zk v):=by
  induction s generalizing c v z with
  | nil =>
    obtain ⟨rfl,_⟩:=h
    simp [totalTime,totalCount,run]
  | cons a s ih =>
    obtain ⟨u,w,x,y,rfl,rfl,⟨_,ht,hr,hg,_⟩,hk⟩:=h
    obtain ⟨ht',hr',he⟩:=ih hk
    unfold line at hg
    simp only [zan,List.sum_append,ht,hr,ht',hr',zY,he,hg,run]
    simp [totalTime,totalCount]
lemma znq {a:Row} {e:zb} {z y:ℝ} {u:Ring3 m}
    (hv:matchRow m d a c v z) (hu:matchRow m d a e u y)
    (he:post d c v= post d e u):v= u:=by
  obtain ⟨_,ht,hr,hg,_⟩:=hv
  obtain ⟨_,ht',hr',hg',_⟩:=hu
  unfold line at hg hg'
  rw [he,hg',ht,ht',hr,hr'] at hg
  exact zbw _ (mul_left_cancel₀ (by positivity: (3:ℝ)^a.count/2^a.time≠0)
    (add_right_cancel hg.symm))
end za.Scan
end
noncomputable section
namespace za.Scan
open za.zd za.Raw Finset Real
open za.Prefix (Row)
open scoped Classical
variable {m d n B k:ℕ} {P:Class m}
def fixedEntry (d n:ℕ) (w:Ring3 m):Class m:=fun c v z =>
  fits d c∧ width d c= n∧ v= w∧ z=0
lemma zil (hd:0< d) (n:ℕ)
    (hp:∀ c v z,P c v z→ fits d c∧ width d c= n∧ z=0)
    (hu:∀ c v z w y,P c v z→ P c w y→ post d c v= post d c w→ v= w) :
    Bound d 0 P 1:=by
  refine Bound.byCount (book d (n/d)) (pay d) (fun _ _ => zp ..)
    (zbh ..).le (fun c v z h => zcV hd (hp _ _ _ h).1 (hp _ _ _ h).2.1) ?_
  intro c _ V z w hw hv
  by_cases hs:V.Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]; exact zp ..
  obtain ⟨v,h⟩:=hs
  have he (u:Ring3 m) (hh:u∈ V):u= v :=
    hu _ _ _ _ _ (hv u hh) (hv v h) ((hw u hh).trans (hw v h).symm)
  rw [sum_eq_single_of_mem v h (fun u hh hn => (hn (he u hh)).elim)]
  rw [zdj,(hp _ _ _ (hv v h)).2.2,neg_zero,exp_zero,mul_one]
lemma zlo (hd:0< d) (n:ℕ) (w:Ring3 m) :
    Bound d 0 (fixedEntry d n w) 1 :=
  zil hd n (fun _ _ _ h => ⟨h.1,h.2.1,h.2.2.2⟩)
    (fun _ _ _ _ _ h g _ => h.2.2.1.trans g.2.2.1.symm)
lemma znp (hd:0< d) (m:ℕ) (a:Row) :
    Bound d 0 (matchRow m d a) 1 :=
  zil hd a.time (fun _ _ _ h => ⟨h.1,h.2.1,h.2.2.2.2⟩)
    (fun _ _ _ _ _ hv hu he => znq hv hu he)
lemma zqp (hd:0< d) (m:ℕ) (s:List Row):Bound d 0 (shape m d s) 1:=by
  induction s with
  | nil => exact Bound.unit ..
  | cons a s ih => exact ((znp hd m a).append ih).weaken (by norm_num)
def shortHead (m d B:ℕ):Class m:=fun c _ z =>
  fits d c∧ width d c≤ B∧ z=0
def first (m d B k:ℕ):Class m:=fun c v z =>
  shortHead m d B c v z∨ longRow m d k c v z
def opening (B:ℕ):ℝ:=((B+1:ℕ):ℝ)*(1+3^B:ℝ)+1
lemma zcy (B:ℕ):0< opening B:=by unfold opening; positivity
lemma zqs (hd:0< d) (m B:ℕ) :
    Bound d 0 (shortHead m d B) (((B+1:ℕ):ℝ)*(1+3^B)):=by
  refine Bound.finiteLengths (B+1) (M:=1+3^B) (by positivity) le_rfl
    (fun c _ _ h => Nat.lt_succ_of_le ((zbS hd c).trans h.2.1)) ?_
  intro n _
  refine Bound.byCount (book d n) (fun c => pay d c*(1+3^B))
    (fun _ _ => mul_nonneg (zp ..) (by positivity))
    (by rw [← sum_mul,zbh,one_mul])
    (fun _ _ _ h => zB.mpr ⟨h.2,h.1.1⟩) ?_
  intro c hc V z w hw hv
  by_cases hs:V.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
    exact mul_nonneg (zp ..) (by positivity)
  have ht:=(hv _ hs.choose_spec).1.2.1
  have he:=(ziA V hw).trans (add_le_add le_rfl
    (pow_le_pow_right₀ (by norm_num) ((zay hc).bound.trans ht)))
  exact (zdq V z he (fun v hh => (hv v hh).1.2.2.ge)).trans_eq (by simp)
lemma zlj (hd:0< d) (h4:4∣ d) (hk:d≤2^(2^k)) (m B:ℕ) :
    Bound d 0 (first m d B k) (opening B) :=
  ((zqs hd m B).union (zdK hd h4 hk m) (R:=first m d B k)
    (fun _ _ _ h => h)).weaken (add_le_add le_rfl (by norm_num))
end za.Scan
end
noncomputable section
namespace za.Scan
open za.zd (Ring3)
open za.Raw Finset Real
open za.Prefix (Row onGrid run totalTime totalCount window zdv)
open scoped Classical
variable {m d n r B k:ℕ} {p:ℝ} {s:List Row} {v w u:Ring3 m}
  {c a b e:zb} {z:ℝ}
def room (t r:ℕ):=2*3^r≤2^t
def across (m d B k:ℕ) (p:ℝ) (s:List Row) (n r:ℕ):Class m:=fun c v z =>
  ∃ a b e,c=(a++b)++e∧ first m d B k a v z∧ line d a v p ∧
    shape m d s b (post d a v) 0∧ fits d e∧ width d e= n∧ e.sum= r ∧
    room (width d (a++b)) ((a++b).sum+r)
lemma near (ha:line d a v p) (hb:shape m d s b (post d a v) 0)
    (hr:room (width d (a++b)) ((a++b).sum+r)) :
    |(3:ℝ)^r*(zk (post d (a++b) v)-run s p)| < 3/8:=by
  obtain ⟨ht,hn,he⟩:=zqq hb
  rw [zY,he,ha]
  rw [zan,List.sum_append,ht,hn] at hr
  exact window _ _ _ _ _ _ (lt_of_le_of_lt (zba _) (by norm_num)) hr
def touch (n r:ℕ) (p:ℝ) (s:List Row) (w u:Ring3 m) :=
  onGrid n r (zk w) (zk u) ∧ |(3:ℝ)^r*(zk u-run s p)| < 3/8
lemma zrr (h:touch n r p s w u) (g:touch n r p s w v):u= v :=
  zbw _ (zdv h.1 g.1 h.2 g.2)
lemma zeR (h:across m d B k p s n r c v z) (hw:post d c v= w) :
    ∃ u,touch n r p s w u ∧
      cat d (cat d (first m d B k) (shape m d s)) (fixedEntry d n u) c v z:=by
  obtain ⟨a,b,e,rfl,hf,ha,hb,he,ht,hr,hh⟩:=h
  let u:=post d (a++b) v
  have hg:=zea d e u
  rw [ht,hr,show post d e u= w from (zY d (a++b) e v).symm.trans hw] at hg
  exact ⟨u,⟨hg,near ha hb hh⟩,a++b,e,z,0,rfl,(add_zero _).symm,
    ⟨a,b,z,0,rfl,(add_zero _).symm,hf,hb⟩,he,ht,rfl,rfl⟩
lemma zit (hd:0< d) (h4:4∣ d) (hk:d≤2^(2^k))
    (m B:ℕ) (p:ℝ) (s:List Row) (n r:ℕ) :
    Bound d 0 (across m d B k p s n r) (opening B):=by
  refine ⟨(zcy _).le,?_⟩
  intro ι S c v z w hi hw hh
  by_cases hs:S.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hs,sum_empty]
    exact (zcy _).le
  obtain ⟨j,hj⟩:=hs
  obtain ⟨u,hu,_⟩:=zeR (hh j hj) (hw j hj)
  have hb:=(((zlj hd h4 hk m B).append (zqp hd m s)).append
    (zlo hd n u)).weaken (show opening B*1*1≤ opening B by simp)
  refine hb.test S c v z w hi hw ?_
  intro i he
  obtain ⟨x,hx,hg⟩:=zeR (hh i he) (hw i he)
  rw [← zrr hx hu]
  exact hg
end za.Scan
end
noncomputable section
namespace za.Scan
open za.zd (Ring3)
open za.Raw za.Full za.zf Finset Real
open za.Prefix (Row)
open scoped Classical
abbrev Stamp:=Step × Bool
abbrev Stub:=ℤ × List Stamp × ℕ × ℕ
def stampFee (b:Stamp):ℝ:=4+describe b.1
def stubFee (q:Stub) :=
  label q.1.natAbs+(mass stampFee q.2.1+(label q.2.2.1+label q.2.2.2))
def origin (B:ℕ) (q:ℤ):ℝ:=(q:ℝ)/2^B
def stencil (d:ℕ) (b:Stamp):Row :=
  ⟨b.1.t,b.1.r,origin (if b.2 then d else b.1.t) (-b.1.c)⟩
lemma zmo:Tokens (fun q:ℤ => label q.natAbs) 4:=by
  let f:=fun q:ℤ => (q.natAbs,decide (0≤ q))
  have hi:Function.Injective f:=by
    intro x y he
    simp only [f,Prod.mk.injEq,decide_eq_decide] at he
    omega
  exact ((zbe.pair zdb).map hi (by intro q; simp [f])).weaken (by norm_num)
lemma zqN:Tokens stampFee (1/2):=by
  have h:=((zde.pair zdb).raise 4).weaken
    (by linarith only [zab]:exp (-4)*(1/2*2)≤1/2)
  unfold stampFee
  simpa only [add_zero] using h
lemma zqS:Tokens stubFee 32 :=
  (zmo.pair (zqN.lists.pair
    (zbe.pair zbe))).weaken (by norm_num)
def splice (m d B k:ℕ):Class m:=fun c v z =>
  ∃ q:Stub,shift (stubFee q)
    (across m d B k (origin B q.1) (q.2.1.map (stencil d)) q.2.2.1 q.2.2.2) c v z
lemma zqK {d k:ℕ} (hd:0< d) (h4:4∣ d) (hk:d≤2^(2^k))
    (m B:ℕ) :
    Bound d 0 (splice m d B k) (opening B*32):=by
  refine Bound.byPieces (mul_nonneg (zcy _).le (by norm_num))
    (fun q:Stub => (zit hd h4 hk m B (origin B q.1)
      (q.2.1.map (stencil d)) q.2.2.1 q.2.2.2).shifted le_rfl (stubFee q)) ?_
        (fun _ _ _ h => h)
  intro S
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (zqS.test S) (zcy _).le
end za.Scan
end
noncomputable section
namespace za.Scan
open za.zd (Ring3)
open za.Raw za.Full Real
open scoped Classical
structure Frame (m:ℕ) where
  c:zb
  v:Ring3 m
  long:Bool
  fee:ℝ
abbrev Table (m:ℕ):=List (Frame m)
variable {m d k B H E:ℕ} {a:Frame m} {s u:Table m} {v w:Ring3 m}
def span (d:ℕ) (a:Frame m):=width d a.c
def next (d:ℕ) (a:Frame m):=post d a.c a.v
def zm (s:Table m):=s.flatMap Frame.c
def dur (d:ℕ) (s:Table m):=width d (zm s)
def rank (s:Table m):=(zm s).sum
structure Large (d k:ℕ) (a:Frame m):Prop where
  canon:Canonical d (span d a) a.v
  wide:8*(d+4)≤ span d a
  lower:span d a≤8*a.c.sum
  upper:2*a.c.sum≤ span d a
  offer:longRow m d k a.c a.v (a.fee-age (span d a)/256)
structure Proper (d B k:ℕ) (a:Frame m):Prop where
  fit:fits d a.c
  pos:0< span d a
  nonneg:0≤ a.fee
  small:a.long= false→ span d a≤ B
  large:a.long= true→ Large d k a
inductive Linked (d B k:ℕ) {m:ℕ}:Ring3 m→ Table m→ Ring3 m→ Prop
  | nil (v:Ring3 m):Linked d B k v [] v
  | cons {a:Frame m} {s:Table m} {w:Ring3 m} :
      Proper d B k a→ Linked d B k (next d a) s w→ Linked d B k a.v (a::s) w
def extreme (d E:ℕ) (a:Frame m):Prop:=a.long= true∧ E< span d a
def light (d E:ℕ) (a:Frame m):=if extreme d E a then 0 else age (span d a)
def aux (d:ℕ) (a:Frame m):ℝ :=
  if a.long then age (span d a) else (span d a:ℝ)
def bump (d H:ℕ) (a:Frame m):ℝ :=
  if a.long then 0 else zad H (span d a) a.c.sum
def tariff (d H:ℕ):ℝ:=30+d+H
def base (d H E:ℕ) (a:Frame m):=a.fee+tariff d H*light d E a
def scale (d:ℕ):ℝ:=100+10*d
@[simp] lemma zrT (m:ℕ):zm ([]:Table m) = []:=rfl
@[simp] lemma zbv (a:Frame m) (s:Table m):zm (a::s)= a.c ++ zm s:=rfl
@[simp] lemma zaL (s u:Table m):zm (s++u)= zm s ++ zm u :=
  List.flatMap_append
@[simp] lemma zcg (d m:ℕ):dur d ([]:Table m)=0:=zrN d
@[simp] lemma zK (d:ℕ) (a:Frame m) (s:Table m) :
    dur d (a::s)= span d a+dur d s:=zan ..
@[simp] lemma zJ (d:ℕ) (s u:Table m):dur d (s++u)= dur d s+dur d u:=by
  simp only [dur,zaL,zan]
@[simp] lemma zrX (m:ℕ):rank ([]:Table m)=0:=rfl
@[simp] lemma zcH (a:Frame m) (s:Table m):rank (a::s)= a.c.sum+rank s :=
  List.sum_append
@[simp] lemma zpc (s u:Table m):rank (s++u)= rank s+rank u:=by
  simp only [rank,zaL,List.sum_append]
lemma Linked.exit (h:Linked d B k v s w):post d (zm s) v= w:=by
  induction h with
  | nil => simp
  | cons _ _ ih => rw [zbv,zY]; exact ih
lemma Linked.all (h:Linked d B k v s w):∀ a∈ s,Proper d B k a:=by
  induction h with
  | nil => simp
  | cons ha _ ih => simpa using And.intro ha ih
lemma Linked.fit (h:Linked d B k v s w):fits d (zm s):=by
  induction h with
  | nil => exact zge d
  | cons ha _ ih => exact zaN.mpr ⟨ha.fit,ih⟩
lemma Linked.append {x:Ring3 m} (h:Linked d B k v s w) (g:Linked d B k w u x) :
    Linked d B k v (s++u) x:=by
  induction h with
  | nil => exact g
  | cons ha _ ih => exact .cons ha (ih g)
lemma Linked.cut (h:Linked d B k v (s++u) w) :
    ∃ x,Linked d B k v s x∧ Linked d B k x u w:=by
  induction s generalizing v with
  | nil => exact ⟨v,.nil _,h⟩
  | cons a s ih =>
    cases h with
    | cons ha ht =>
      obtain ⟨x,hx,hy⟩:=ih ht
      exact ⟨x,.cons ha hx,hy⟩
lemma Linked.nonempty (h:Linked d B k v (a::s) w) :
    v= a.v∧ Proper d B k a∧ Linked d B k (next d a) s w:=by
  cases h with
  | cons ha ht => exact ⟨rfl,ha,ht⟩
lemma zbN (d:ℕ):100≤ scale d:=by unfold scale; simp
lemma zhE (d:ℕ):0< scale d:=lt_of_lt_of_le (by norm_num) (zbN d)
lemma zcR (d H:ℕ):30≤ tariff d H:=by
  unfold tariff; linarith only [Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) H]
lemma zcr (d E:ℕ) (a:Frame m):0≤ light d E a:=by
  unfold light; split
  · exact le_rfl
  exact (zM _).le
lemma zbU (d:ℕ) (a:Frame m):0≤ aux d a:=by
  unfold aux; split
  · exact (zM _).le
  exact Nat.cast_nonneg _
lemma zff (d H:ℕ) (a:Frame m):0≤ bump d H a:=by
  unfold bump; split
  · exact le_rfl
  exact zcC ..
lemma Proper.zbt (h:Proper d B k a) (H E:ℕ):0≤ base d H E a :=
  add_nonneg h.nonneg (mul_nonneg (le_trans (by norm_num) (zcR d H)) (zcr ..))
end za.Scan
end
noncomputable section
namespace za.Scan
open za.zd (Ring3)
open za.Raw za.Full Real
open scoped Classical
variable {m d k B:ℕ} {a:Frame m} {b:Step}
def levelOf (d:ℕ) (b:Stamp):=if b.2 then d else b.1.t
structure Stamped (d B:ℕ) (a:Frame m) (b:Stamp):Prop where
  match':matchRow m d (stencil d b) a.c a.v 0
  cost:stampFee b≤ scale d*aux d a
  depth:levelOf d b≤ B
  mag : |(b.1.c:ℝ)| ≤ 2^(2*B+1)
lemma affine {j:ℕ} (a:Frame m)
    (h: (3:ℝ)^a.c.sum*zg j a.v =
      2^(span d a)*(zg j (next d a)+(b.c:ℝ))) :
    line d a.c a.v (origin j (-b.c)):=by
  unfold zg next span at h
  unfold line origin
  rw [Int.cast_neg]
  field_simp
  linear_combination-h
lemma Proper.zqv (h:Proper d B k a) (hl:a.long= false) :
    ∃ b:Stamp,Stamped d B a b:=by
  obtain ⟨c,hc⟩:=zea d a.c a.v
  let t:=span d a
  let b:Step:=⟨t,a.c.sum,c⟩
  have he: (3:ℝ)^b.r*zg t a.v=2^b.t*(zg t (next d a)+(b.c:ℝ)):=by
    change (3:ℝ)^a.c.sum*(2^t*zk a.v) =
      2^t*(2^t*zk (post d a.c a.v)+(c:ℝ))
    rw [← hc]
    change (3:ℝ)^a.c.sum*(2^t*zk a.v)=2^t*(2^t*_+(_-2^t*_))
    ring
  have ht:b.t≤ B:=h.small hl
  have hr:b.r≤ b.t:=h.fit.bound
  have hx:=zbj t (next d a)
  have hy:=zbj t a.v
  refine ⟨(b,false),⟨h.fit,rfl,rfl,affine (b:=b) (j:=t) a he,rfl⟩,?_,ht,?_⟩
  · rw [stampFee,aux,if_neg (by simp [hl])]
    have hp: (1:ℝ)≤ b.t:=by exact_mod_cast (show 1≤ b.t from h.pos)
    have hh:=zdm hr hx hy he
    change 4+describe b≤ scale d*b.t
    change describe b≤16*age b.t+4*(b.t:ℝ)+4*b.t at hh
    linarith only [hh,hp,zcY b.t,mul_le_mul_of_nonneg_right
      (zbN d) (Nat.cast_nonneg b.t)]
  · have hu: (3:ℝ)^b.r*2^t≤2^b.t*2^(2*B):=by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((zbo _).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))) (by positivity)
    exact zbX hu
      (hx.trans (pow_le_pow_right₀ (by norm_num) (by change b.t≤2*B; omega))) hy he
lemma Proper.zna (h:Proper d B k a) (hl:a.long= true) (hd:d≤ B) :
    ∃ b:Stamp,Stamped d B a b:=by
  have hg:=h.large hl
  obtain ⟨c,hc⟩:=hg.canon.motion h.fit.bound
  let b:Step:=⟨span d a,a.c.sum,c⟩
  have hm:Motion d (zg d (next d a)) b (zg d a.v):=hc
  have hr:zn b:=⟨hg.lower,hg.upper⟩
  have hx:=zbj d (next d a)
  refine ⟨(b,true),⟨h.fit,rfl,rfl,affine (b:=b) (j:=d) a hm.link,rfl⟩,?_,hd,?_⟩
  · rw [stampFee,aux,if_pos hl]
    change 4+describe b≤ scale d*age b.t
    have hu:=mul_le_mul_of_nonneg_left (zah b.t) (Nat.cast_nonneg d)
    unfold scale
    linarith only [zfH hm hx hr,zah b.t,hu,Nat.cast_nonneg (α:=ℝ) d]
  · have he: (3:ℝ)^b.r≤2^b.t :=
      (zbo _).trans (pow_le_pow_right₀ (by norm_num) hr.2)
    exact (zbX (mul_le_mul_of_nonneg_right he (by positivity)) hx hm.small
      hm.link).trans (pow_le_pow_right₀ (by norm_num) (by omega))
lemma Proper.stamp (h:Proper d B k a) (hd:d≤ B) :
    ∃ b:Stamp,Stamped d B a b:=by
  cases he:a.long with
  | false => exact h.zqv he
  | true => exact h.zna he hd
end za.Scan
end
noncomputable section
namespace za.Scan
open za.zd (Ring3)
open za.Raw za.Full Real
open scoped Classical
variable {m d k B H E:ℕ} {a:Frame m} {s:Table m} {v w:Ring3 m}
def anchor (B:ℕ):=label (2^(3*B+1))
lemma ziD (B:ℕ):0≤ anchor B:=by
  unfold anchor label
  exact mul_nonneg (by norm_num) (log_nonneg (by simp))
lemma Proper.reference (h:Proper d B k a) (hd:d≤ B) :
    ∃ q,line d a.c a.v (origin B q)∧ label q.natAbs≤ anchor B:=by
  obtain ⟨b,hb⟩:=h.stamp hd
  let n:=levelOf d b
  let q:ℤ:=2^(B-n)*(-b.1.c)
  have hn:n≤ B:=hb.depth
  have he:origin B q= origin n (-b.1.c):=by
    unfold origin q
    push_cast
    rw [show (2:ℝ)^B=2^(B-n)*2^n by rw [← pow_add,Nat.sub_add_cancel hn]]
    field_simp
  refine ⟨q,by rw [he]; exact hb.match'.2.2.2.1,?_⟩
  have ht : |(q:ℝ)| ≤ 2^(3*B+1):=by
    unfold q
    push_cast
    rw [abs_mul,abs_of_pos (by positivity:0<(2:ℝ)^(B-n)),abs_neg]
    exact (mul_le_mul_of_nonneg_left hb.mag (by positivity)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega))
  apply zcn
  have ht': (q.natAbs:ℝ)≤2^(3*B+1):=by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]; exact ht
  exact_mod_cast ht'
lemma Proper.firstRow (h:Proper d B k a) (H E:ℕ) :
    ∃ y,first m d B k a.c a.v y∧ y≤ base d H E a:=by
  cases he:a.long with
  | false => exact ⟨0,Or.inl ⟨h.fit,h.small he,rfl⟩,h.zbt H E⟩
  | true =>
    have hh:=(h.large he).offer
    refine ⟨_,Or.inr hh,?_⟩
    exact (sub_le_self _ (div_nonneg (zM _).le (by norm_num))).trans
      (le_add_of_nonneg_right (mul_nonneg (le_trans (by norm_num) (zcR d H))
        (zcr ..)))
lemma Linked.stamps (h:Linked d B k v s w) (hd:d≤ B) :
    ∃ l,shape m d (l.map (stencil d)) (zm s) v 0 ∧
      mass stampFee l≤ scale d*mass (aux d) s:=by
  induction h with
  | nil => exact ⟨[],⟨rfl,rfl⟩,by simp⟩
  | @cons a s w ha _ ih =>
    obtain ⟨b,hb⟩:=ha.stamp hd
    obtain ⟨l,hl,he⟩:=ih
    refine ⟨b::l,⟨a.c,zm s,0,0,rfl,(add_zero _).symm,hb.match',hl⟩,?_⟩
    rw [zq,zq,mul_add]
    exact add_le_add hb.cost he
lemma Linked.zem (h:Linked d B k v s w):rank s≤ dur d s:=h.fit.bound
lemma Linked.zbt (h:Linked d B k v s w) (H E:ℕ) :
    0≤ mass (base d H E) s:=zN fun a ha => (h.all a ha).zbt H E
def rateD (t:ℕ):=2*log (1+2*(t:ℝ))
lemma zen (t:ℕ):0≤ rateD t:=mul_nonneg (by norm_num)
  (log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) t]))
lemma zpg:Monotone rateD:=by
  intro i j he
  exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) (by norm_num)))) (by norm_num)
lemma zpf {r t:ℕ} (hr:r≤ t) (d:ℕ):label t+label r≤ scale d*rateD t:=by
  have he:=log_le_log (by positivity: (0:ℝ)<1+t)
    (show 1+(t:ℝ)≤1+2*t by linarith only [Nat.cast_nonneg (α:=ℝ) t])
  have hm:=zcn hr
  have hh:=mul_le_mul_of_nonneg_right (zbN d) (zen t)
  have hn:=zen t
  unfold rateD label at *
  linarith only [he,hm,hh,hn]
end za.Scan
end
noncomputable section
namespace za.Scan
open za.zd (Ring3)
open za.Raw za.Full za.zf Real
open scoped Classical
structure Rules (d B k:ℕ) (K J:ℝ):Prop where
  hd:0< d
  wide:d+4≤ B
  four:4∣ d
  powerOf:d≤2^(2^k)
  price:1≤ K
  strips:∀ m H,Bound d power (strip m d H B) K
  start:0≤ J
  slack: (opening B*32+1/8)*exp (-J)*K≤1/2
def joint (B:ℕ) (J:ℝ):=anchor B+J
def enough (J:ℝ) (E:ℕ):=∀ t> E,J≤ age t/256
def separator (m d B k:ℕ) (J:ℝ):Class m:=fun c v z =>
  shift J (fun c v y => splice m d B k c v y∨ longRow m d k c v y) c v z
def grammar (m d H B k:ℕ) (J:ℝ):Class m :=
  cat d (strip m d H B)
    (star d (cat d (separator m d B k J) (strip m d H B)))
variable {d B k k₀ m H:ℕ} {J K:ℝ}
lemma zpS (hd:zI d k₀) (hb:d+4≤ B) (hk:k₀≤ k) :
    ∃ K J,Rules d B k K J:=by
  obtain ⟨K,hp,hs⟩:=zqR hd.pos hd.entropy hb
  have ht:d≤2^(2^k):=hd.fitsScale.trans
    (pow_le_pow_right₀ (by decide) (pow_le_pow_right₀ (by decide) hk))
  let M:=opening B*32+1/8
  have hM:1≤ M:=by
    unfold M opening
    linarith only [show 0≤((B+1:ℕ):ℝ)*(1+3^B) by positivity]
  have hn:=one_le_mul_of_one_le_of_one_le hM hp
  let J:=4+log (M*K)
  refine ⟨K,J,hd.pos,hb,hd.exactFour,ht,hp,hs,add_nonneg (by norm_num) (log_nonneg hn),?_⟩
  change M*exp (-(4+log (M*K)))*K≤1/2
  rw [neg_add,exp_add,exp_neg (log _),exp_log (zero_lt_one.trans_le hn)]
  have hi:M*K≠0:=(zero_lt_one.trans_le hn).ne'
  exact le_trans (le_of_eq (show M*(exp (-4)*(M*K)⁻¹)*K= exp (-4) by
    rw [show M*(exp (-4)*(M*K)⁻¹)*K= exp (-4)*(M*K)*(M*K)⁻¹ by ring,
      mul_assoc,mul_inv_cancel₀ hi,mul_one])) (zab.trans (by norm_num))
lemma Rules.zdz (h:Rules d B k K J):0≤ joint B J :=
  add_nonneg (ziD _) h.start
lemma zkP {G:ℕ} (hg:512*J≤ G):enough J (2^G):=by
  intro t ht
  have ht': (2:ℝ)^G≤1+t:=by
    exact_mod_cast (show (2:ℕ)^G≤1+t by omega)
  have he:=log_le_log (by positivity) ht'
  rw [log_pow] at he
  unfold age
  linarith only [he,hg,mul_le_mul_of_nonneg_left zaF (Nat.cast_nonneg G)]
lemma Rules.zlR (h:Rules d B k K J) (m H:ℕ) :
    Bound d power (grammar m d H B k J) (K*2):=by
  let Q:Class m:=fun c v y => splice m d B k c v y∨ longRow m d k c v y
  have hq:=(zqK h.hd h.four h.powerOf m B).union
    (zdK h.hd h.four h.powerOf m) (R:=Q) (fun _ _ _ h => h)
  have hs:Bound d power (separator m d B k J) ((opening B*32+1/8)*exp (-J)) :=
    hq.zaY le_rfl zaI.le (fun _ _ _ ⟨y,hy,hz⟩ => ⟨y,hy,hz.ge⟩)
  exact (h.strips m H).append ((hs.append (h.strips m H)).weaken h.slack).starBound
end za.Scan
end
noncomputable section
namespace za.Scan
open za.zd (Ring3)
open za.Raw za.Full Real
open scoped Classical
variable {m d H B k E:ℕ} {J:ℝ} {v:Ring3 m} {c e:zb}
  {x y:ℝ} {a:Frame m}
lemma zlS (m d H B k:ℕ) (J:ℝ) (v:Ring3 m) :
    grammar m d H B k J [] v 0 :=
  ⟨[],[],0,0,rfl,(add_zero _).symm,⟨zcO ..,Nat.zero_le _⟩,zcO ..⟩
lemma zlT (hs: (c++e).sum≤ m) (hc:tile m d H B c v x)
    (he:grammar m d H B k J e (post d c v) y) :
    grammar m d H B k J (c++e) v (x+y):=by
  obtain ⟨f,g,z,t,rfl,rfl,⟨hf,_⟩,hg⟩:=he
  refine ⟨c++f,g,x+z,t,(List.append_assoc ..).symm,(add_assoc ..).symm,
    ⟨zeD hc hf,?_⟩,by rw [zY]; exact hg⟩
  rw [← List.append_assoc,List.sum_append] at hs
  omega
lemma zgp (hc:separator m d B k J c v x)
    (he:grammar m d H B k J e (post d c v) y) :
    grammar m d H B k J (c++e) v (x+y):=by
  obtain ⟨f,g,z,t,rfl,rfl,hf,hg⟩:=he
  refine ⟨[],c++(f++g),0,x+(z+t),rfl,(zero_add _).symm,
    ⟨zcO ..,Nat.zero_le _⟩,?_⟩
  rw [zeb,← List.append_assoc,← add_assoc]
  exact zeD ⟨c,f,x,z,rfl,rfl,hc,hf⟩ (by rw [zY]; exact hg)
lemma zqH (d H B t:ℕ):smallFee d H B t≤ tariff d H*age t:=by
  have hp:=mul_le_mul_of_nonneg_left (zah t)
    (show 0≤(d:ℝ)+H by positivity)
  have hh:=zah t
  unfold age at hp hh
  unfold smallFee tariff overhead age label
  split <;> linarith only [hh,hp]
lemma zns (d H t:ℕ):mediumFee t≤ tariff d H*age t:=by
  have hp:=mul_le_mul_of_nonneg_right (zcR d H) (zM t).le
  have hh:=zah t
  unfold mediumFee media label
  unfold age at *
  linarith only [hh,hp]
lemma Proper.zrj (h:Proper d B k a) (H:ℕ) (he : ¬extreme d E a) :
    ∃ z,tile m d H B a.c a.v z∧ z≤ base d H E a+scale d*bump d H a:=by
  rw [base,light,if_neg he]
  cases hl:a.long with
  | false =>
    let t:=span d a
    let P:=zad H t a.c.sum
    have hf:free m d H B t a.c a.v P:=⟨h.fit,rfl,h.pos,h.small hl,rfl⟩
    refine ⟨P+smallFee d H B t,Or.inl ⟨t,P,hf,rfl⟩,?_⟩
    rw [bump,if_neg (by simp [hl])]
    have hh:=mul_le_mul_of_nonneg_right (zbN d) (zcC H t a.c.sum)
    change P+_≤ a.fee+_+_*P
    unfold P
    linarith only [hh,zqH d H B t,h.nonneg,zcC H t a.c.sum]
  | true =>
    have hg:=h.large hl
    have ht:zt m d (span d a) a.c a.v 0 :=
      ⟨h.fit,rfl,hg.canon.toOpenRun,hg.wide,hg.lower,hg.upper,rfl⟩
    refine ⟨_,Or.inr ⟨_,0,ht,rfl⟩,?_⟩
    rw [bump,if_pos hl,mul_zero,add_zero,zero_add]
    exact (zns ..).trans (le_add_of_nonneg_left h.nonneg)
lemma Proper.zkZ (h:Proper d B k a) (H:ℕ)
    (he:extreme d E a) (hj:enough J E) :
    ∃ z,separator m d B k J a.c a.v z∧ z≤ base d H E a+scale d*bump d H a:=by
  have hh:=(h.large he.1).offer
  refine ⟨_,⟨_,Or.inr hh,rfl⟩,?_⟩
  rw [base,light,if_pos he,bump,if_pos he.1]
  linarith only [hj _ he.2]
end za.Scan
end
noncomputable section
namespace za.Scan
open za.zd (Ring3)
open za.Raw za.Full Real
open scoped Classical
variable {m d H B k E:ℕ} {J K κ:ℝ} {v w:Ring3 m}
  {a:Frame m} {s t:Table m}
def crossCost (d:ℕ) (κ:ℝ) (s t:Table m):=κ+mass (aux d) s+rateD (dur d t)
def available (d:ℕ) (a:Frame m) (s t:Table m) :=
  room (dur d (a::s)) (rank (a::s)+rank t)
lemma zkp (h:0≤κ) (d:ℕ) (s t:Table m) :
    0≤ crossCost d κ s t :=
  add_nonneg (add_nonneg h (zN (fun _ _ => zbU ..))) (zen _)
lemma Linked.zqL (h:Linked d B k v ((a::s)++t) w) (hd:d≤ B)
    (hc:available d a s t) (H E:ℕ) :
    ∃ z,splice m d B k (zm ((a::s)++t)) v z ∧
      z≤ mass (base d H E) ((a::s)++t)+anchor B +
        scale d*mass (aux d) s+scale d*rateD (dur d t):=by
  obtain ⟨x,hx,ht⟩:=h.cut
  obtain ⟨rfl,ha,hs⟩:=hx.nonempty
  obtain ⟨q,hq,hq'⟩:=ha.reference hd
  obtain ⟨y,hy,hy'⟩:=ha.firstRow H E
  obtain ⟨l,hl,hl'⟩:=hs.stamps hd
  let u:Stub:=(q,l,dur d t,rank t)
  refine ⟨y+stubFee u,⟨u,y,?_,rfl⟩,?_⟩
  · refine ⟨a.c,zm s,zm t,?_,hy,hq,hl,ht.fit,rfl,rfl,hc⟩
    rw [zaL,zbv]
  · have hh:=zpf ht.zem d
    have h₁:=hs.zbt H E
    have h₂:=ht.zbt H E
    rw [zF,zq]
    simp only [stubFee,u]
    linarith only [hq',hy',hl',hh,h₁,h₂]
lemma Linked.zog (h:Linked d B k v ((a::s)++t) w) (hr:Rules d B k K J)
    (hc:available d a s t) (H E:ℕ) :
    ∃ z,separator m d B k J (zm ((a::s)++t)) v z ∧
      z≤ mass (base d H E) ((a::s)++t)+scale d*crossCost d (joint B J) s t:=by
  obtain ⟨z,hz,he⟩:=h.zqL (by have:=hr.wide; omega) hc H E
  refine ⟨z+J,⟨z,Or.inl hz,rfl⟩,?_⟩
  have hs:=mul_le_mul_of_nonneg_right (zbN d) hr.zdz
  have hn:=hr.zdz
  unfold crossCost joint at *
  linarith only [he,hs,hn]
end za.Scan
end
noncomputable section
namespace za.Scan
open za.zd (Ring3)
open za.Raw za.Full Real
open scoped Classical
inductive Route (d H:ℕ) (κ:ℝ) {m:ℕ}:Table m→ℝ→ Prop
  | nil:Route d H κ (m:=m) [] 0
  | one {s:Table m} {x:ℝ} (a:Frame m) :
      Route d H κ s x→ Route d H κ (a::s) (bump d H a+x)
  | pair {a:Frame m} {s t u:Table m} {x:ℝ} :
      available d a s t→ Route d H κ u x →
        Route d H κ (((a::s)++t)++u) (crossCost d κ s t+x)
variable {m d H B k E:ℕ} {J K κ x y:ℝ} {v w:Ring3 m}
  {a:Frame m} {s t u:Table m}
lemma Route.nonneg (h:Route d H κ s x) (hk:0≤κ):0≤ x:=by
  induction h with
  | nil => exact le_rfl
  | one _ _ ih => exact add_nonneg (zff ..) ih
  | pair _ _ ih => exact add_nonneg (zkp hk ..) ih
lemma Route.append (h:Route d H κ s x) (g:Route d H κ t y) :
    Route d H κ (s++t) (x+y):=by
  induction h with
  | nil => simpa using g
  | one a _ ih => rw [List.cons_append,add_assoc]; exact .one a ih
  | pair h _ ih => rw [List.append_assoc,add_assoc]; exact .pair h ih
lemma Route.plain (d H:ℕ) (κ:ℝ) (s:Table m) :
    Route d H κ s (mass (bump d H) s):=by
  induction s with
  | nil => exact .nil
  | cons a s ih => exact .one a ih
lemma Route.single (d H:ℕ) (κ:ℝ) (a:Frame m) :
    Route d H κ [a] (bump d H a):=by simpa using Route.one (d:=d) (H:=H) (κ:=κ) a .nil
lemma Route.link (h:available d a s t) (H:ℕ) (κ:ℝ) :
    Route d H κ ((a::s)++t) (crossCost d κ s t):=by
  simpa using Route.pair (H:=H) (κ:=κ) h .nil
lemma Route.recover (h:Route d H (joint B J) s x)
    (hr:Rules d B k K J) (he:enough J E)
    (hs:Linked d B k v s w) (hm:rank s≤ m) :
    ∃ z,grammar m d H B k J (zm s) v z ∧
      z≤ mass (base d H E) s+scale d*x:=by
  induction h generalizing v with
  | nil => exact ⟨0,zlS ..,by simp⟩
  | @one s x a _ ih =>
    obtain ⟨rfl,ha,ht⟩:=hs.nonempty
    obtain ⟨z,hz,hz'⟩:=ih ht ((Nat.le_add_left ..).trans (zcH a s ▸ hm))
    by_cases hh:extreme d E a
    · obtain ⟨y,hy,hy'⟩:=ha.zkZ H hh he
      exact ⟨_,zgp hy hz,by rw [zq]; linarith only [hy',hz']⟩
    · obtain ⟨y,hy,hy'⟩:=ha.zrj H hh
      exact ⟨_,zlT hm hy hz,by rw [zq]; linarith only [hy',hz']⟩
  | @pair a s t u x h _ ih =>
    obtain ⟨p,hp,hu⟩:=hs.cut
    have hn:rank u≤ m:=(Nat.le_add_left ..).trans ((zpc _ _).symm.trans_le hm)
    obtain ⟨z,hz,hz'⟩:=ih hu hn
    obtain ⟨y,hy,hy'⟩:=hp.zog hr h H E
    rw [← hp.exit] at hz
    rw [zaL,zF]
    exact ⟨_,zgp hy hz,by linarith only [hy',hz']⟩
end za.Scan
end
noncomputable section
namespace zc.PowerWindows
open Finset
def running (F:ℕ→ℝ):ℕ→ℝ
  | 0 => F 0
  | j+1 => max (running F j) (F (j+1))
def gain (F:ℕ→ℝ) (j:ℕ):ℝ:=running F j-running F (j-1)
def mass (μ:ℕ→ℝ) (x b:ℕ):ℝ :=∑ i∈ Ioc x b,μ i
lemma zpV (F:ℕ→ℝ) (n:ℕ) (C:ℝ) :
    running F n≤ C↔∀ i≤ n,F i≤ C:=by
  induction n with
  | zero => simp [running]
  | succ n ih =>
    rw [running,max_le_iff,ih]
    constructor
    · rintro ⟨h,h'⟩ i hi
      rcases Nat.eq_or_lt_of_le hi with he | hl
      · exact he.symm ▸ h'
      · exact h i (Nat.le_of_lt_succ hl)
    · intro h
      exact ⟨fun i hi => h i (Nat.le_succ_of_le hi),h _ le_rfl⟩
lemma zdD (F:ℕ→ℝ) (j:ℕ):F j≤ running F j :=
  (zpV F j _).mp le_rfl j le_rfl
lemma zhB (F:ℕ→ℝ):Monotone (running F):=by
  apply monotone_nat_of_le_succ
  intro j
  rw [running]
  exact le_max_left _ _
lemma zlE (F:ℕ→ℝ) (j:ℕ):0≤ gain F j :=
  sub_nonneg.mpr (zhB F (Nat.sub_le j 1))
lemma zhA {F:ℕ→ℝ} {j:ℕ} (h:0< gain F j) :
    running F j= F j:=by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [gain,Nat.add_sub_cancel,running,sub_pos,lt_max_iff,lt_self_iff_false,
      false_or] at h
    exact max_eq_right h.le
lemma zpu {F:ℕ→ℝ} {a j:ℕ} {C:ℝ}
    (h:0< gain F j) (hjump:F j≤ F a+C):running F j-running F a≤ C:=by
  rw [zhA h]
  linarith [zdD F a]
lemma zN {μ:ℕ→ℝ} (hμ:∀ i,0≤μ i) (x b:ℕ):0≤ mass μ x b :=
  sum_nonneg fun i _ => hμ i
lemma zaV {μ:ℕ→ℝ} (hμ:∀ i,0≤μ i) {x y b c:ℕ}
    (hl:y≤ x) (hr:b≤ c):mass μ x b≤ mass μ y c :=
  sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc hl hr) fun i _ _ => hμ i
lemma zgU {F:ℕ→ℝ} {a j:ℕ} (h:a≤ j) :
    mass (gain F) a j= running F j-running F a:=by
  induction j,h using Nat.le_induction with
  | base => simp [mass]
  | succ j hj ih =>
    change (∑ i∈ Ioc a j,gain F i)=_ at ih
    rw [mass,sum_Ioc_succ_top hj,ih,gain,Nat.add_sub_cancel]
    ring
lemma znm {F:ℕ→ℝ} (h0:F 0=0) (n:ℕ) :
    F n≤ mass (gain F) 0 n:=by
  rw [zgU (Nat.zero_le _),running,h0,sub_zero]
  exact zdD F n
lemma znn {F:ℕ→ℝ} {a j:ℕ} {C:ℝ} (haj:a≤ j)
    (h:0< gain F j) (hjump:F j≤ F a+C):mass (gain F) a j≤ C:=by
  rw [zgU haj]
  exact zpu h hjump
end zc.PowerWindows
end
noncomputable section
namespace zc.PowerWindows
open Real
def dyadic (a j:ℕ):ℕ:=2^j*a
lemma zkF (a:ℕ):dyadic a 0= a:=by simp [dyadic]
lemma zfP (a j:ℕ):dyadic a (j+1)=2*dyadic a j:=by
  simp only [dyadic,pow_succ',mul_assoc]
lemma zgG (a j:ℕ):a≤ dyadic a j:=by
  simpa [dyadic] using Nat.mul_le_mul_right a (one_le_pow₀ (n:=j) (by decide:1≤2))
lemma zhg {a:ℕ} (ha:1≤ a) (j:ℕ): (2:ℝ)^j≤ dyadic a j:=by
  have h:2^j≤ dyadic a j:=by
    simpa [dyadic] using Nat.mul_le_mul_left (2^j) ha
  exact_mod_cast h
def Doubling (r:ℕ→ℝ) (ε K:ℝ) (a₀:ℕ):Prop :=
  ∀ a≥ a₀,r a≤ exp (ε*a)→ r (2*a)≤ K*r a
lemma zkB {r:ℕ→ℝ} {ε K:ℝ} {a₀:ℕ}
    (hK:1≤ K) (hK₀:K≤ exp (ε*a₀)) (h₀:r a₀≤ exp (ε*a₀))
    (hs:Doubling r ε K a₀) (j:ℕ) :
    r (dyadic a₀ j)≤ min (K^j*r a₀) (exp (ε*dyadic a₀ j)):=by
  suffices h:K≤ exp (ε*dyadic a₀ j) ∧
      r (dyadic a₀ j)≤ min (K^j*r a₀) (exp (ε*dyadic a₀ j)) from h.2
  induction j with
  | zero =>
    simp only [zkF,pow_zero,one_mul,le_min_iff]
    exact ⟨hK₀,le_rfl,h₀⟩
  | succ j ih =>
    obtain ⟨ha,hb⟩:=le_min_iff.mp ih.2
    have hstep:=hs (dyadic a₀ j) (zgG a₀ j) hb
    have hexp:exp (ε*dyadic a₀ (j+1)) =
        exp (ε*dyadic a₀ j)*exp (ε*dyadic a₀ j):=by
      rw [zfP,← exp_add,Nat.cast_mul,Nat.cast_ofNat]
      congr 1
      ring
    rw [hexp,zfP,pow_succ',mul_assoc]
    refine ⟨ih.1.trans (le_mul_of_one_le_right (exp_pos _).le (hK.trans ih.1)),?_⟩
    apply le_min
    · exact hstep.trans (mul_le_mul_of_nonneg_left ha (zero_le_one.trans hK))
    · exact hstep.trans ((mul_le_mul_of_nonneg_left hb (zero_le_one.trans hK)).trans
        (mul_le_mul_of_nonneg_right ih.1 (exp_pos _).le))
lemma zmn (K:ℝ):∃ P:ℕ,2≤ P∧ K≤(2:ℝ)^P:=by
  obtain ⟨j,hj⟩:=pow_unbounded_of_one_lt K (by norm_num: (1:ℝ)<2)
  refine ⟨max 2 j,le_max_left _ _,hj.le.trans ?_⟩
  exact pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
lemma zkA {a₀:ℕ} (ha₀:1≤ a₀) {m:ℝ} (hm:0≤ m) :
    ∃ j:ℕ,m< dyadic a₀ j∧(2:ℝ)^j≤2*(1+m):=by
  classical
  have h:∃ j:ℕ,m< dyadic a₀ j:=by
    obtain ⟨j,hj⟩:=pow_unbounded_of_one_lt m (by norm_num: (1:ℝ)<2)
    exact ⟨j,hj.trans_le (zhg ha₀ j)⟩
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  cases he:Nat.find h with
  | zero =>
    rw [pow_zero]
    linarith
  | succ j =>
    have hprev: (dyadic a₀ j:ℝ)≤ m :=
      not_lt.mp (Nat.find_min h (m:=j) (by omega))
    rw [pow_succ]
    linarith [zhg ha₀ j]
lemma zeC {r:ℕ→ℝ} {ε K m gap:ℝ} {a₀ P:ℕ} (ha₀:1≤ a₀)
    (hK:1≤ K) (hK₀:K≤ exp (ε*a₀)) (h₀:r a₀≤ exp (ε*a₀))
    (hs:Doubling r ε K a₀) (hP:K≤(2:ℝ)^P)
    (hm:0≤ m) (hgap:∀ a≥ a₀,m<(a:ℝ)→ gap≤ r a) :
    gap≤(exp (ε*a₀)*2^P)*(1+m)^P:=by
  obtain ⟨j,hj,hpow⟩:=zkA ha₀ hm
  have hKj:K^j≤(2*(1+m))^P:=by
    calc
      K^j≤((2:ℝ)^P)^j:=pow_le_pow_left₀ (zero_le_one.trans hK) hP j
      _=((2:ℝ)^j)^P:=by rw [← pow_mul,pow_mul']
      _≤(2*(1+m))^P:=pow_le_pow_left₀ (by positivity) hpow P
  calc
    gap≤ r (dyadic a₀ j):=hgap _ (zgG _ _) hj
    _≤ K^j*r a₀:=(le_min_iff.mp (zkB hK hK₀ h₀ hs j)).1
    _≤ K^j*exp (ε*a₀) :=
      mul_le_mul_of_nonneg_left h₀ (pow_nonneg (zero_le_one.trans hK) j)
    _≤(2*(1+m))^P*exp (ε*a₀) :=
      mul_le_mul_of_nonneg_right hKj (exp_pos _).le
    _=_:=by rw [mul_pow]; ring
end zc.PowerWindows
end
noncomputable section
namespace zc.PowerWindows
open Finset Real
lemma zF {μ:ℕ→ℝ} {x y b:ℕ} (hxy:x≤ y) (hyb:y≤ b) :
    mass μ x y+mass μ y b= mass μ x b:=by
  induction b,hyb using Nat.le_induction with
  | base => simp [mass]
  | succ b hb ih =>
    unfold mass at ih ⊢
    rw [sum_Ioc_succ_top hb,sum_Ioc_succ_top (hxy.trans hb),← add_assoc,ih]
lemma zno (μ:ℕ→ℝ) (x:ℕ):mass μ x (x+1)=μ (x+1):=by
  rw [mass,sum_Ioc_succ_top le_rfl]
  simp
def Reaches (μ:ℕ→ℝ) (b:ℕ) (a:ℕ) (r:ℕ):Prop :=
  r= b∨(1≤ r∧ r≤ b∧(a:ℝ)≤ mass μ (b-r) b)
lemma zeo (μ:ℕ→ℝ) (b a:ℕ):∃ r,Reaches μ b a r:=⟨b,Or.inl rfl⟩
def zj (μ:ℕ→ℝ) (b a:ℕ):ℕ:=by
  classical
  exact Nat.find (zeo μ b a)
lemma zel (μ:ℕ→ℝ) (b a:ℕ):Reaches μ b a (zj μ b a):=by
  classical
  exact Nat.find_spec (zeo μ b a)
lemma zej {μ:ℕ→ℝ} {a b r:ℕ} (h:Reaches μ b a r):zj μ b a≤ r:=by
  classical
  exact Nat.find_min' (zeo μ b a) h
lemma zcG (μ:ℕ→ℝ) (b a:ℕ):zj μ b a≤ b:=zej (Or.inl rfl)
lemma zek (μ:ℕ→ℝ) {b:ℕ} (hb:1≤ b) (a:ℕ):1≤ zj μ b a:=by
  rcases zel μ b a with h | h
  · exact h.symm ▸ hb
  · exact h.1
lemma zhq {μ:ℕ→ℝ} {B:ℝ} (hB:0≤ B) (hμ:∀ i,μ i≤ B)
    (b a:ℕ):mass μ (b-zj μ b a) b≤(a:ℝ)+B:=by
  generalize hr:zj μ b a= r
  have hrb:r≤ b:=hr ▸ zcG μ b a
  by_cases hz:r=0
  · simp [hz,mass]
    positivity
  have hp:b-r+1≤ b:=by omega
  have htail:mass μ (b-r+1) b≤(a:ℝ):=by
    by_cases he:b-r+1= b
    · simp [he,mass]
    have hsub:b-r+1= b-(r-1):=by omega
    rw [hsub]
    apply le_of_not_gt
    intro h
    have hr':zj μ b a≤ r-1 :=
      zej (Or.inr ⟨by omega,by omega,h.le⟩)
    omega
  rw [← zF (Nat.le_succ (b-r)) hp,zno]
  linarith [hμ (b-r+1)]
lemma zlH {μ:ℕ→ℝ} (hμ:∀ i,0≤μ i) {x b a:ℕ}
    (h:mass μ x b<(a:ℝ)):b-x≤ zj μ b a:=by
  rcases zel μ b a with he | ⟨_,_,hhit⟩
  · rw [he]
    exact Nat.sub_le _ _
  · by_contra! hsmall
    have hleft:x≤ b-zj μ b a:=by omega
    exact h.not_ge (hhit.trans (zaV hμ hleft le_rfl))
def WindowStep (μ:ℕ→ℝ) (b:ℕ) (ε K:ℝ) (a₀:ℕ):Prop :=
  Doubling (fun a => (zj μ b a:ℝ)) ε K a₀
lemma zrP {μ:ℕ→ℝ} (hμ:∀ i,0≤μ i)
    {b a₀ P:ℕ} {ε K:ℝ} (ha₀:1≤ a₀) (hK:1≤ K)
    (hK₀:K≤ exp (ε*a₀)) (h₀: (zj μ b a₀:ℝ)≤ exp (ε*a₀))
    (hs:WindowStep μ b ε K a₀) (hP:K≤(2:ℝ)^P) (x:ℕ) :
    ((b-x:ℕ):ℝ)≤(exp (ε*a₀)*2^P)*(1+mass μ x b)^P:=by
  refine zeC (r:=fun a => (zj μ b a:ℝ)) ha₀ hK hK₀ h₀ hs hP
    (zN hμ x b) ?_
  intro a _ ha
  exact_mod_cast zlH hμ ha
end zc.PowerWindows
end
noncomputable section
namespace zc.PowerWindows
open Finset Real
def PowerAt (μ:ℕ→ℝ) (P:ℕ) (C:ℝ) (b:ℕ):Prop :=
  ∀ x:ℕ,((b-x:ℕ):ℝ)≤ C*(1+mass μ x b)^P
lemma zoF {μ:ℕ→ℝ} (hμ:∀ i,0≤μ i)
    {P b:ℕ} {C D:ℝ} (h:PowerAt μ P C b) (hCD:C≤ D):PowerAt μ P D b:=by
  intro x
  exact (h x).trans (mul_le_mul_of_nonneg_right hCD
    (pow_nonneg (add_nonneg zero_le_one (zN hμ x b)) P))
lemma zlI {μ:ℕ→ℝ} (hμ:∀ i,0≤μ i)
    {P b:ℕ} {C:ℝ} (hP:P≠0) (hC:0≤ C) (h:PowerAt μ P C b) (x:ℕ) :
    ((b-x:ℕ):ℝ)^(P:ℝ)⁻¹≤ C^(P:ℝ)⁻¹*(1+mass μ x b):=by
  have hbase:=add_nonneg zero_le_one (zN hμ x b)
  have ht:=rpow_le_rpow (by positivity) (h x) (by positivity:0≤(P:ℝ)⁻¹)
  rwa [mul_rpow hC (pow_nonneg hbase P),pow_rpow_inv_natCast hbase hP] at ht
lemma zqW {ι:Type*} {μ:ℕ→ℝ} (hμ:∀ i,0≤μ i)
    (S:Finset ι) (x b:ι→ℕ) {N:ℕ}
    (hdis: (↑S:Set ι).PairwiseDisjoint (fun i => Ioc (x i) (b i)))
    (hN:∀ i∈ S,b i≤ N) :
    ∑ i∈ S,mass μ (x i) (b i)≤ mass μ 0 N:=by
  unfold mass
  rw [← sum_biUnion hdis]
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hμ i)
  intro t ht
  obtain ⟨i,hi,hi'⟩:=mem_biUnion.mp ht
  exact Ioc_subset_Ioc (Nat.zero_le _) (hN i hi) hi'
lemma zqV {ι:Type*} {μ:ℕ→ℝ} (hμ:∀ i,0≤μ i)
    (S:Finset ι) (x b:ι→ℕ) {N P:ℕ} {C:ℝ} (hP:P≠0) (hC:0≤ C)
    (hdis: (↑S:Set ι).PairwiseDisjoint (fun i => Ioc (x i) (b i)))
    (hN:∀ i∈ S,b i≤ N) (h:∀ i∈ S,PowerAt μ P C (b i)) :
    (∑ i∈ S,((b i-x i:ℕ):ℝ)^(P:ℝ)⁻¹) ≤
      C^(P:ℝ)⁻¹*((S.card:ℝ)+mass μ 0 N):=by
  calc
    _ ≤ ∑ i∈ S,C^(P:ℝ)⁻¹*(1+mass μ (x i) (b i)) :=
      sum_le_sum fun i hi => zlI hμ hP hC (h i hi) (x i)
    _= C^(P:ℝ)⁻¹*((S.card:ℝ) + ∑ i∈ S,mass μ (x i) (b i)):=by
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
    _≤_:=mul_le_mul_of_nonneg_left
      (add_le_add_right (zqW hμ S x b hdis hN) _) (rpow_nonneg hC _)
end zc.PowerWindows
end
noncomputable section
namespace zc.PowerWindows
open Finset
lemma zkn {μ W:ℕ→ℝ} (hμ:∀ i,0≤μ i) (hW:∀ i,0≤ W i)
    {D:ℝ} (hD:0≤ D) {N:ℕ} {S:Finset ℕ} (hS:∀ b∈ S,b≤ N)
    (hwit:∀ b∈ S,∃ x< b,D*mass μ x b≤ mass W x b) :
    D*(∑ b∈ S,μ b)≤ mass W 0 N:=by
  induction N using Nat.strong_induction_on generalizing S with
  | h N ih =>
    rcases S.eq_empty_or_nonempty with he | hne
    · rw [he,sum_empty,mul_zero]
      exact zN hW _ _
    let b:=S.max' hne
    have hb:b∈ S:=S.max'_mem hne
    have hbN:=hS b hb
    obtain ⟨x,hxb,hx⟩:=hwit b hb
    let L:=S.filter fun i => i≤ x
    let R:=S.filter fun i => ¬ i≤ x
    have hleft:D*(∑ i∈ L,μ i)≤ mass W 0 x :=
      ih x (hxb.trans_le hbN) (fun _ hi => (mem_filter.mp hi).2)
        (fun i hi => hwit i (mem_filter.mp hi).1)
    have hright: (∑ i∈ R,μ i)≤ mass μ x b:=by
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hμ i)
      intro i hi
      obtain ⟨hiS,hix⟩:=mem_filter.mp hi
      exact mem_Ioc.mpr ⟨lt_of_not_ge hix,S.le_max' i hiS⟩
    have hsplit: (∑ i∈ L,μ i)+(∑ i∈ R,μ i) = ∑ i∈ S,μ i :=
      sum_filter_add_sum_filter_not S (fun i => i≤ x) μ
    rw [← hsplit,mul_add]
    calc
      _≤ mass W 0 x+mass W x b :=
        add_le_add hleft ((mul_le_mul_of_nonneg_left hright hD).trans hx)
      _= mass W 0 b:=zF (Nat.zero_le _) hxb.le
      _≤ mass W 0 N:=zaV hW le_rfl hbN
def Controlled (μ W:ℕ→ℝ) (D:ℝ) (b:ℕ):Prop :=
  ∀ x< b,mass W x b≤ D*mass μ x b
def controlledSet (μ W:ℕ→ℝ) (D:ℝ) (S:Finset ℕ):Finset ℕ:=by
  classical
  exact S.filter (Controlled μ W D)
lemma zcw {μ W:ℕ→ℝ} {D:ℝ} {S:Finset ℕ} {b:ℕ} :
    b∈ controlledSet μ W D S↔ b∈ S∧ Controlled μ W D b:=by
  classical
  exact mem_filter
lemma zkf (μ W:ℕ→ℝ) (D:ℝ) (S:Finset ℕ) :
    controlledSet μ W D S ⊆ S:=fun _ h => (zcw.mp h).1
lemma zkh {μ W:ℕ→ℝ} (hμ:∀ i,0≤μ i) (hW:∀ i,0≤ W i)
    {D:ℝ} (hD:0≤ D) {N:ℕ} {S:Finset ℕ} (hS:∀ b∈ S,b≤ N) :
    D*(∑ b∈ S \ controlledSet μ W D S,μ b)≤ mass W 0 N:=by
  apply zkn hμ hW hD (fun b h => hS b (mem_sdiff.mp h).1)
  intro b hb
  have hbad : ¬ Controlled μ W D b :=
    fun h => (mem_sdiff.mp hb).2 (zcw.mpr ⟨(mem_sdiff.mp hb).1,h⟩)
  unfold Controlled at hbad
  push Not at hbad
  obtain ⟨x,hx,h⟩:=hbad
  exact ⟨x,hx,h.le⟩
lemma zkg {μ W:ℕ→ℝ} (hμ:∀ i,0≤μ i) (hW:∀ i,0≤ W i)
    {D loss:ℝ} (hD:0< D) {N:ℕ} {S:Finset ℕ} (hS:∀ b∈ S,b≤ N)
    (hbudget:mass W 0 N≤ D*loss) :
    (∑ b∈ S \ controlledSet μ W D S,μ b)≤ loss :=
  (mul_le_mul_iff_right₀ hD).mp ((zkh hμ hW hD.le hS).trans hbudget)
lemma zfw {μ W:ℕ→ℝ} {D:ℝ} {b:ℕ}
    (h:Controlled μ W D b) (r:ℕ):mass W (b-r) b≤ D*mass μ (b-r) b:=by
  rcases (Nat.sub_le b r).eq_or_lt with he | hl
  · simp [he,mass]
  · exact h _ hl
end zc.PowerWindows
end
noncomputable section
namespace zc.PowerWindows
open Finset Real
def badSet (μ:ℕ→ℝ) (S:Finset ℕ) (ε:ℝ) (a:ℕ):Finset ℕ :=
  S.filter fun b => exp (ε*a)<(zj μ b a:ℝ)
lemma zdM {μ:ℕ→ℝ} {S:Finset ℕ} {ε:ℝ} {a b:ℕ} :
    b∈ badSet μ S ε a↔ b∈ S∧ exp (ε*a)<(zj μ b a:ℝ):=mem_filter
lemma zlq {μ:ℕ→ℝ} (hμ:∀ i,0≤μ i) {B:ℝ} (hB:0≤ B)
    (hcap:∀ i,μ i≤ B) (S:Finset ℕ) (a c:ℕ) :
    (∑ b∈ S with c∈ Ioc (b-zj μ b a) b,μ b)≤(a:ℝ)+B:=by
  let T:=S.filter fun b => c∈ Ioc (b-zj μ b a) b
  change (∑ b∈ T,μ b)≤_
  rcases T.eq_empty_or_nonempty with he | hne
  · rw [he,sum_empty]
    positivity
  let b:=T.max' hne
  have hb:b∈ T:=T.max'_mem hne
  have hc:=(mem_Ioc.mp (mem_filter.mp hb).2).1
  refine le_trans ?_ (zhq hB hcap b a)
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hμ i)
  intro i hi
  have hi':=(mem_Ioc.mp (mem_filter.mp hi).2).2
  exact mem_Ioc.mpr ⟨hc.trans_le hi',T.le_max' i hi⟩
lemma zpO {μ:ℕ→ℝ} (hμ:∀ i,0≤μ i) {B:ℝ} (hB:0≤ B)
    (hcap:∀ i,μ i≤ B) {a:ℕ} (ha:B≤(a:ℝ)) {S R:Finset ℕ}
    (h:∀ b∈ S,∃ c∈ R,c∈ Ioc (b-zj μ b a) b) :
    (∑ b∈ S,μ b) ≤ ∑ _c∈ R,2*(a:ℝ):=by
  calc
    _ ≤ ∑ b∈ S,∑ c∈ R,if c∈ Ioc (b-zj μ b a) b then μ b else 0:=by
      refine sum_le_sum ?_
      intro b hb
      obtain ⟨c,hc,hw⟩:=h b hb
      have ht:=single_le_sum (f:=fun i => if i∈ Ioc (b-zj μ b a) b then μ b else 0)
        (s:=R) (fun _ _ => by split <;> first | exact hμ _ | exact le_rfl) hc
      simpa only [if_pos hw] using ht
    _≤_:=by
      rw [sum_comm]
      refine sum_le_sum ?_
      intro c _
      rw [← sum_filter]
      exact (zlq hμ hB hcap S a c).trans (by linarith)
lemma zkD {ε L:ℝ} (hε:0<ε) (hL:0≤ L) (J:Finset ℕ)
    (h:∀ j∈ J,ε*(↑(2^j:ℕ):ℝ)/2≤ L) :
    (∑ j∈ J,2*(↑(2^j:ℕ):ℝ))≤(8/ε)*L:=by
  rcases J.eq_empty_or_nonempty with he | hne
  · rw [he,sum_empty]
    positivity
  let k:=J.max' hne
  have hk:ε*(2:ℝ)^k/2≤ L:=by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using h k (J.max'_mem hne)
  have hsub:J ⊆ range (k+1) :=
    fun j hj => mem_range.mpr (Nat.lt_succ_of_le (J.le_max' j hj))
  calc
    _ ≤ ∑ j∈ range (k+1),2*(↑(2^j:ℕ):ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _≤_:=by
      simp only [Nat.cast_pow,Nat.cast_ofNat,← mul_sum,geom_sum_eq (by norm_num: (2:ℝ)≠1)]
      rw [div_mul_eq_mul_div,le_div_iff₀ hε,pow_succ]
      linarith
def RowWitnesses (μ L:ℕ→ℝ) (S R J:Finset ℕ) (ε:ℝ):Prop :=
  ∀ j∈ J,∀ b∈ badSet μ S ε (2^j),∃ c∈ R,
    c∈ Ioc (b-zj μ b (2^j)) b∧ε*(↑(2^j:ℕ):ℝ)/2≤ L c
lemma ziV {μ L:ℕ→ℝ} (hμ:∀ i,0≤μ i) {B ε:ℝ} (hB:0≤ B)
    (hcap:∀ i,μ i≤ B) (hε:0<ε) {S R J:Finset ℕ}
    (ha:∀ j∈ J,B≤(↑(2^j:ℕ):ℝ)) (hL:∀ c∈ R,0≤ L c)
    (hwit:RowWitnesses μ L S R J ε) :
    (∑ j∈ J,∑ b∈ badSet μ S ε (2^j),μ b)≤(8/ε) * ∑ c∈ R,L c:=by
  calc
    _ ≤ ∑ j∈ J,∑ c∈ R,
        if ε*(↑(2^j:ℕ):ℝ)/2≤ L c then 2*(↑(2^j:ℕ):ℝ) else 0:=by
      refine sum_le_sum ?_
      intro j hj
      rw [← sum_filter]
      refine zpO hμ hB hcap (ha j hj) ?_
      intro b hb
      obtain ⟨c,hc,hwin,hrow⟩:=hwit j hj b hb
      exact ⟨c,mem_filter.mpr ⟨hc,hrow⟩,hwin⟩
    _≤_:=by
      rw [sum_comm,mul_sum]
      refine sum_le_sum ?_
      intro c hc
      rw [← sum_filter]
      exact zkD hε (hL c hc) _ (fun _ hj => (mem_filter.mp hj).2)
end zc.PowerWindows
end
noncomputable section
namespace zc.PowerWindows
open Finset Real
lemma zjU {μ:ℕ→ℝ} {S J:Finset ℕ} {ε loss:ℝ}
    (hJ:J.Nonempty) (hbad: (∑ j∈ J,∑ b∈ badSet μ S ε (2^j),μ b)≤ J.card*loss) :
    ∃ j∈ J,∃ E ⊆ S,(∑ b∈ S \ E,μ b)≤ loss ∧
      ∀ b∈ E,(zj μ b (2^j):ℝ)≤ exp (ε*(↑(2^j:ℕ):ℝ)):=by
  have hsum: (∑ j∈ J,∑ b∈ badSet μ S ε (2^j),μ b) ≤ ∑ _j∈ J,loss:=by
    simpa only [sum_const,nsmul_eq_mul] using hbad
  obtain ⟨j,hj,hj'⟩:=exists_le_of_sum_le hJ hsum
  let T:=badSet μ S ε (2^j)
  refine ⟨j,hj,S \ T,sdiff_subset,?_,?_⟩
  · have heq:S \ (S \ T)= T:=by
      ext b
      change b∈ S \ (S \ badSet μ S ε (2^j))↔ b∈ badSet μ S ε (2^j)
      simp only [mem_sdiff,zdM]
      tauto
    rw [heq]
    exact hj'
  · intro b hb
    have hh:=mem_sdiff.mp hb
    exact not_lt.mp fun h => hh.2 (zdM.mpr ⟨hh.1,h⟩)
lemma zjQ {μ:ℕ→ℝ} {S T E:Finset ℕ} (ht:T ⊆ S) (he:E ⊆ T)
    {x y:ℝ} (h₁: (∑ b∈ S \ T,μ b)≤ x) (h₂: (∑ b∈ T \ E,μ b)≤ y) :
    (∑ b∈ S \ E,μ b)≤ x+y:=by
  have hs:=sum_sdiff (f:=μ) ht
  have ht':=sum_sdiff (f:=μ) he
  have he':=sum_sdiff (f:=μ) (Subset.trans he ht)
  linarith
lemma zqi {μ W L:ℕ→ℝ} (hμ:∀ i,0≤μ i) (hW:∀ i,0≤ W i)
    {ε B D loss:ℝ} (hε:0<ε) (hB:0≤ B) (hcap:∀ i,μ i≤ B) (hD:0< D)
    {S R J:Finset ℕ} {N:ℕ} (hJ:J.Nonempty) (hS:∀ b∈ S,b≤ N)
    (ha:∀ j∈ J,B≤(↑(2^j:ℕ):ℝ)) (hL:∀ c∈ R,0≤ L c)
    (hWloss:mass W 0 N≤ D*loss)
    (hLloss: (8/ε)*(∑ c∈ R,L c)≤ J.card*loss)
    (hwit:RowWitnesses μ L (controlledSet μ W D S) R J ε) :
    ∃ j∈ J,∃ E ⊆ S,(∑ b∈ S \ E,μ b)≤2*loss ∧
      ∀ b∈ E,Controlled μ W D b ∧
        (zj μ b (2^j):ℝ)≤ exp (ε*(↑(2^j:ℕ):ℝ)):=by
  have h₁:=zkg hμ hW hD hS hWloss
  have h₂:=ziV hμ hB hcap hε ha hL hwit
  obtain ⟨j,hj,E,he,hl,hr⟩:=zjU hJ (h₂.trans hLloss)
  have ht:=zkf μ W D S
  refine ⟨j,hj,E,Subset.trans he ht,?_,fun b hb => ?_⟩
  · rw [two_mul]
    exact zjQ ht he h₁ hl
  · exact ⟨(zcw.mp (he hb)).2,hr b hb⟩
lemma zrA {ε K:ℝ} (hε:0<ε) (hK:1≤ K)
    {J:Finset ℕ} (hJ:J.Nonempty)
    (hstart:∀ j∈ J,K≤ exp (ε*(↑(2^j:ℕ):ℝ))) :
    ∃ P:ℕ,2≤ P∧∃ C:ℝ,0< C ∧
      ∀ (μ W L:ℕ→ℝ) (B D loss:ℝ) (S R:Finset ℕ) (N:ℕ),
      (∀ i,0≤μ i)→(∀ i,0≤ W i)→0≤ B→(∀ i,μ i≤ B)→0< D →
      (∀ b∈ S,b≤ N)→(∀ j∈ J,B≤(↑(2^j:ℕ):ℝ))→(∀ c∈ R,0≤ L c) →
      mass W 0 N≤ D*loss→(8/ε)*(∑ c∈ R,L c)≤ J.card*loss →
      RowWitnesses μ L (controlledSet μ W D S) R J ε →
      (∀ b∈ S,Controlled μ W D b→∀ j∈ J,WindowStep μ b ε K (2^j)) →
      ∃ E ⊆ S,(∑ b∈ S \ E,μ b)≤2*loss∧∀ b∈ E,PowerAt μ P C b:=by
  obtain ⟨P,hP,hp⟩:=zmn K
  let top:=J.max' hJ
  refine ⟨P,hP,exp (ε*(↑(2^top:ℕ):ℝ))*2^P,by positivity,?_⟩
  intro μ W L B D loss S R N hμ hW hB hcap hD hS ha hL h₁ h₂ hwit hs
  obtain ⟨j,hj,E,he,hl,hseed⟩ :=
    zqi hμ hW hε hB hcap hD hJ hS ha hL h₁ h₂ hwit
  refine ⟨E,he,hl,?_⟩
  intro b hb
  obtain ⟨hc,hr⟩:=hseed b hb
  have hwindow:PowerAt μ P (exp (ε*(↑(2^j:ℕ):ℝ))*2^P) b :=
    zrP hμ (one_le_pow₀ (by decide)) hK (hstart j hj) hr (hs b (he hb) hc j hj) hp
  refine zoF hμ hwindow (mul_le_mul_of_nonneg_right ?_ (by positivity))
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hε.le
  exact Nat.cast_le.mpr (pow_le_pow_right₀ (by decide:1≤2) (J.le_max' j hj))
end zc.PowerWindows
end
noncomputable section
namespace zc.PowerWindows
open Finset Real
def LengthCover (W L:ℕ→ℝ) (R:Finset ℕ) (b:ℕ):Prop :=
  ∀ r≤ b,(r:ℝ)≤ mass W (b-r) b +
    ∑ c∈ R with c∈ Ioc (b-r) b,exp (L c)
lemma zki {μ W:ℕ→ℝ} {b a:ℕ} {B D:ℝ}
    (hc:Controlled μ W D b) (hD:0≤ D) (hB:0≤ B) (hcap:∀ i,μ i≤ B)
    (ha:B≤(a:ℝ)):mass W (b-zj μ b a) b≤2*D*a:=by
  calc
    _≤ D*mass μ (b-zj μ b a) b:=zfw hc _
    _≤ D*((a:ℝ)+B):=mul_le_mul_of_nonneg_left (zhq hB hcap b a) hD
    _≤_:=by linarith [mul_le_mul_of_nonneg_left ha hD]
lemma zqu {W L:ℕ→ℝ} {R:Finset ℕ} {b r:ℕ} {γ T H:ℝ}
    (hW:∀ i,0≤ W i) (hγ:0<γ) (hrow:∀ c∈ R,γ≤ W c)
    (hlen:LengthCover W L R b) (hr:r≤ b) (hm:mass W (b-r) b≤ H)
    (hshort:∀ c∈ R,c∈ Ioc (b-r) b→ L c≤ T) :
    (r:ℝ)≤ H+H/γ*exp T:=by
  let U:=R.filter fun c => c∈ Ioc (b-r) b
  have hc: (U.card:ℝ)≤ H/γ:=by
    apply (le_div_iff₀ hγ).mpr
    calc
      _ = ∑ _c∈ U,γ:=by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ c∈ U,W c:=sum_le_sum fun c h => hrow c (mem_filter.mp h).1
      _≤ mass W (b-r) b :=
        sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) (fun i _ _ => hW i)
      _≤ H:=hm
  refine (hlen r hr).trans (add_le_add hm ?_)
  calc
    _ ≤ ∑ _c∈ U,exp T:=by
      refine sum_le_sum ?_
      intro c h
      exact exp_le_exp.mpr (hshort c (mem_filter.mp h).1 (mem_filter.mp h).2)
    _=(U.card:ℝ)*exp T:=by rw [sum_const,nsmul_eq_mul]
    _≤_:=mul_le_mul_of_nonneg_right hc (exp_pos _).le
lemma zpM {μ W L:ℕ→ℝ} {S R J:Finset ℕ}
    {B D ε γ:ℝ} (hW:∀ i,0≤ W i) (hD:0≤ D)
    (hB:0≤ B) (hcap:∀ i,μ i≤ B) (hγ:0<γ) (hrow:∀ c∈ R,γ≤ W c)
    (hlen:∀ b∈ S,LengthCover W L R b)
    (ha:∀ j∈ J,B≤(↑(2^j:ℕ):ℝ))
    (hscale:∀ j∈ J,let a:ℝ:=↑(2^j:ℕ)
      2*D*a+(2*D*a)/γ*exp (ε*a/2)≤ exp (ε*a)) :
    RowWitnesses μ L (controlledSet μ W D S) R J ε:=by
  intro j hj b hb
  obtain ⟨hb',hbad⟩:=zdM.mp hb
  obtain ⟨hbS,hc⟩:=zcw.mp hb'
  have hm:=zki hc hD hB hcap (ha j hj)
  by_contra! hshort
  apply hbad.not_ge
  refine le_trans (zqu hW hγ hrow (hlen b hbS) (zcG μ b _) hm ?_) (hscale j hj)
  intro c hc hwin
  exact (hshort c hc hwin).le
end zc.PowerWindows
end
noncomputable section
namespace zc.PowerWindows
open Finset Real
def ze (M t:ℕ):ℕ:=16^M*t
lemma zby (M t:ℕ):ze (M+1) t=16*ze M t:=by
  simp only [ze,pow_succ',mul_assoc]
lemma zgb (t:ℕ):Monotone (fun M => ze M t):=by
  intro i j hij
  exact Nat.mul_le_mul_right _ (pow_le_pow_right₀ (by decide:1≤16) hij)
lemma zdC (M t:ℕ):t≤ ze M t:=by
  have h:=zgb t (Nat.zero_le M)
  simpa only [ze,pow_zero,one_mul] using h
lemma zmT {W:ℕ→ℝ} (hW:∀ i,0≤ W i)
    {b M t r:ℕ} {a D:ℝ} (ha:0≤ a) (hm:M≠0) (hM:64*D≤(M:ℝ))
    (hbudget:mass W (b-ze M t*r) b≤2*D*a) :
    ∃ u:ℕ,t*r≤ u∧16*u≤ ze M t*r ∧
      mass W (b-16*u) (b-u)≤ a/32:=by
  let F:=fun j => mass W (b-ze j t*r) b
  have hs: (∑ i∈ range M,(F (i+1)-F i)) ≤ ∑ _i∈ range M,a/32:=by
    rw [sum_range_sub,sum_const,nsmul_eq_mul,card_range]
    have h₁:F M≤2*D*a:=hbudget
    have h₂:0≤ F 0:=zN hW _ _
    linarith [mul_le_mul_of_nonneg_right hM ha]
  obtain ⟨j,hj,h⟩:=exists_le_of_sum_le (nonempty_range_iff.mpr hm) hs
  have h₁:=Nat.mul_le_mul_right r (zdC j t)
  have h₂:=Nat.mul_le_mul_right r (zgb t (Nat.succ_le_of_lt (mem_range.mp hj)))
  change ze (j+1) t*r≤ ze M t*r at h₂
  rw [zby,mul_assoc] at h₂
  refine ⟨ze j t*r,h₁,h₂,?_⟩
  unfold F at h
  rw [zby,mul_assoc] at h
  have hi:b-16*(ze j t*r)≤ b-ze j t*r:=by omega
  have he:=zF (μ:=W) hi (Nat.sub_le _ _)
  linarith
lemma zla {μ W:ℕ→ℝ} {a b K r:ℕ} {D:ℝ} (hD:0≤ D)
    (hc:Controlled μ W D b) (hK:1≤ K) (hr:zj μ b a= r)
    (hfail:K*r< zj μ b (2*a)) :
    K*r< b∧(a:ℝ)≤ mass μ (b-r) b∧ mass W (b-K*r) b≤2*D*a:=by
  have hkb:=hfail.trans_le (zcG μ b (2*a))
  have hrk:r≤ K*r:=by simpa only [one_mul] using Nat.mul_le_mul_right r hK
  have hhit: (a:ℝ)≤ mass μ (b-r) b:=by
    have h:=zel μ b a
    rw [hr] at h
    exact (h.resolve_left (ne_of_lt (hrk.trans_lt hkb))).2.2
  have hrp:1≤ r:=hr ▸ zek μ (by omega:1≤ b) a
  have hmiss:mass μ (b-K*r) b≤(↑(2*a:ℕ):ℝ):=by
    apply le_of_not_gt
    intro h
    exact hfail.not_ge (zej (Or.inr ⟨hrp.trans hrk,hkb.le,h.le⟩))
  refine ⟨hkb,hhit,(zfw hc _).trans ?_⟩
  refine (mul_le_mul_of_nonneg_left hmiss hD).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)
end zc.PowerWindows
end
noncomputable section
namespace zc.PowerWindows
open Finset Real
def AnnulusCharge (μ W:ℕ→ℝ) (b a₀ M t:ℕ) (κ:ℝ):Prop :=
  ∀ a≥ a₀,∀ r:ℕ,(a:ℝ)/2≤ r→ ze M t*r< b →
    ∀ u:ℕ,t*r≤ u→16*u≤ ze M t*r →
    mass W (b-16*u) (b-u)≤(a:ℝ)/32 →
    mass μ (b-r) b≤3*(a:ℝ)/64+2*log (1+2*ze M t*r)+κ
lemma ziE {K r a₀ a:ℕ} {ε κ:ℝ} (hε:0≤ε) (hε':ε≤1/32)
    (hslack:2*log (1+2*(K:ℝ))+κ<57*(a₀:ℝ)/64)
    (ha:a₀≤ a) (hr: (r:ℝ)≤ exp (ε*a)) :
    3*(a:ℝ)/64+2*log (1+2*K*r)+κ<(a:ℝ):=by
  have he:1≤ exp (ε*a):=one_le_exp (by positivity)
  have hk:1+2*(K:ℝ)*r≤(1+2*K)*exp (ε*a):=by
    linarith [mul_le_mul_of_nonneg_left hr (by positivity: (0:ℝ)≤2*K)]
  have hlog:=log_le_log (by positivity) hk
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at hlog
  linarith [Nat.cast_le (α:=ℝ) |>.mpr ha,
    mul_le_mul_of_nonneg_right hε' (Nat.cast_nonneg (α:=ℝ) a)]
lemma zrO {μ W:ℕ→ℝ} {b a₀ M t:ℕ} {ε B D κ:ℝ}
    (hW:∀ i,0≤ W i) (hD:0≤ D) (hc:Controlled μ W D b)
    (hm:M≠0) (hM:64*D≤(M:ℝ)) (ht:1≤ t)
    (hε:0≤ε) (hε':ε≤1/32) (hB:2*B≤(a₀:ℝ))
    (hunit:∀ r≤ b,mass μ (b-r) b≤(r:ℝ)+B)
    (hslack:2*log (1+2*(ze M t:ℝ))+κ<57*(a₀:ℝ)/64)
    (hcharge:AnnulusCharge μ W b a₀ M t κ) :
    WindowStep μ b ε (ze M t:ℝ) a₀:=by
  intro a ha hr
  change (zj μ b a:ℝ)≤ exp (ε*a) at hr
  change (zj μ b (2*a):ℝ)≤(ze M t:ℝ)*zj μ b a
  rw [← Nat.cast_mul,Nat.cast_le]
  by_contra! hfail
  have hK:=ht.trans (zdC M t)
  obtain ⟨hb,hhit,hbudget⟩:=zla hD hc hK rfl hfail
  have hlarge: (a:ℝ)/2≤(zj μ b a:ℝ):=by
    linarith [hunit _ (zcG μ b a),Nat.cast_le (α:=ℝ) |>.mpr ha]
  obtain ⟨u,hlow,hhigh,hlight⟩ :=
    zmT hW (Nat.cast_nonneg a) hm hM hbudget
  have hcst:=hcharge a ha _ hlarge hb u hlow hhigh hlight
  exact (ziE hε hε' hslack ha hr).not_ge (hhit.trans hcst)
end zc.PowerWindows
end
noncomputable section
namespace zc.PowerWindows
open Finset Real
lemma zli {ε D γ B κ:ℝ} {a₀ M t:ℕ} {J:Finset ℕ}
    (hε:0<ε) (hε':ε≤1/32) (hD:0< D) (hγ:0<γ)
    (hB:0≤ B) (hB₀:2*B≤(a₀:ℝ))
    (hm:M≠0) (hM:64*D≤(M:ℝ)) (ht:1≤ t)
    (hstart: (ze M t:ℝ)≤ exp (ε*a₀))
    (hslack:2*log (1+2*(ze M t:ℝ))+κ<57*(a₀:ℝ)/64)
    (hJ:J.Nonempty) (hseed:∀ j∈ J,a₀≤2^j)
    (hscale:∀ j∈ J,let a:ℝ:=↑(2^j:ℕ)
      2*D*a+(2*D*a)/γ*exp (ε*a/2)≤ exp (ε*a)) :
    ∃ P:ℕ,2≤ P∧∃ C:ℝ,0< C ∧
      ∀ (μ W L:ℕ→ℝ) (loss:ℝ) (S R:Finset ℕ) (N:ℕ),
      (∀ i,0≤μ i)→(∀ i,0≤ W i)→(∀ i,μ i≤ B) →
      (∀ b∈ S,b≤ N)→(∀ c∈ R,0≤ L c)→(∀ c∈ R,γ≤ W c) →
      mass W 0 N≤ D*loss→(8/ε)*(∑ c∈ R,L c)≤ J.card*loss →
      (∀ b∈ S,∀ r≤ b,mass μ (b-r) b≤(r:ℝ)+B) →
      (∀ b∈ S,LengthCover W L R b)→(∀ b∈ S,AnnulusCharge μ W b a₀ M t κ) →
      ∃ E ⊆ S,(∑ b∈ S \ E,μ b)≤2*loss ∧
        (∑ b∈ S,μ b)-2*loss ≤ ∑ b∈ E,μ b ∧
        (∀ b∈ E,PowerAt μ P C b) ∧
        ∀ {ι:Type} (I:Finset ι) (x b:ι→ℕ),
          (↑I:Set ι).PairwiseDisjoint (fun i => Ioc (x i) (b i)) →
          (∀ i∈ I,b i∈ E) →
          (∑ i∈ I,((b i-x i:ℕ):ℝ)^(P:ℝ)⁻¹) ≤
            C^(P:ℝ)⁻¹*((I.card:ℝ)+mass μ 0 N):=by
  have hK:1≤(ze M t:ℝ):=by exact_mod_cast ht.trans (zdC M t)
  have hstep:∀ j∈ J,(ze M t:ℝ)≤ exp (ε*(↑(2^j:ℕ):ℝ)):=by
    intro j hj
    exact hstart.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hseed j hj)) hε.le))
  obtain ⟨P,hP,C,hC,hmain⟩:=zrA hε hK hJ hstep
  refine ⟨P,hP,C,hC,?_⟩
  intro μ W L loss S R N hμ hW hcap hS hL hrow h₁ h₂ hunit hlen hcharge
  have ha:∀ j∈ J,B≤(↑(2^j:ℕ):ℝ) :=
    fun j hj => le_trans (by linarith:B≤(a₀:ℝ)) (Nat.cast_le.mpr (hseed j hj))
  have hwit:=zpM hW hD.le hB hcap hγ hrow hlen ha hscale
  have hdouble:∀ b∈ S,Controlled μ W D b→∀ j∈ J,
      WindowStep μ b ε (ze M t:ℝ) (2^j):=by
    intro b hb hc j hj a hja
    exact zrO hW hD.le hc hm hM ht hε.le hε' hB₀
      (hunit b hb) hslack (hcharge b hb) a ((hseed j hj).trans hja)
  obtain ⟨E,he,hl,hs⟩ :=
    hmain μ W L B D loss S R N hμ hW hB hcap hD hS ha hL h₁ h₂ hwit hdouble
  refine ⟨E,he,hl,?_,hs,?_⟩
  · linarith [sum_sdiff (f:=μ) he]
  · intro ι I x b hdis hb
    exact zqV hμ I x b (by omega) hC.le hdis
      (fun i hi => hS _ (he (hb i hi))) (fun i hi => hs _ (hb i hi))
end zc.PowerWindows
end
noncomputable section
namespace za.Scan
open za.Raw Finset Real
open scoped Classical
structure Board (d B k:ℕ) {m:ℕ} (s:Table m):Prop where
  ok:∀ a∈ s,Proper d B k a
variable {m d B k i:ℕ} {a b:Frame m} {s t u p q r:Table m}
lemma Board.left (h:Board d B k (s++t)):Board d B k s :=
  ⟨fun a ha => h.ok a (List.mem_append_left _ ha)⟩
lemma Board.right (h:Board d B k (s++t)):Board d B k t :=
  ⟨fun a ha => h.ok a (List.mem_append_right _ ha)⟩
lemma Board.head (h:Board d B k (a::s)):Proper d B k a :=
  h.ok _ (List.mem_cons_self ..)
lemma Board.tail (h:Board d B k (a::s)):Board d B k s :=
  ⟨fun b hb => h.ok b (List.mem_cons_of_mem _ hb)⟩
lemma Board.middle (h:Board d B k (p++a::q)):Proper d B k a:=h.right.head
lemma Board.zfO (h:Board d B k s) (he:dur d s=0):s=[]:=by
  cases s with
  | nil => rfl
  | cons a s => have:=h.head.pos; rw [zK] at he; omega
lemma Board.zem (h:Board d B k s):rank s≤ dur d s:=by
  induction s with
  | nil => simp
  | cons a s ih => rw [zcH,zK]; exact Nat.add_le_add h.head.fit.bound (ih h.tail)
lemma zhk (h:Board d B k s)
    (hp:s= p++q) (ht:s= t++u) (he:dur d p= dur d t):p= t:=by
  rcases List.append_eq_append_iff.mp (hp.symm.trans ht) with ⟨r,rfl,_⟩|⟨r,rfl,_⟩
  · rw [zJ] at he
    rw [ht] at h
    rw [h.left.right.zfO (by omega),List.append_nil]
  · rw [zJ] at he
    rw [hp] at h
    rw [h.left.right.zfO (by omega),List.append_nil]
structure Inside (d:ℕ) (s:Table m) (i:ℕ) (p:Table m) (a:Frame m):Prop where
  part:∃ q,s= p++a::q
  lt:dur d p< i
  le:i≤ dur d p+span d a
lemma Inside.unique (h:Board d B k s)
    (h₁:Inside d s i p a) (h₂:Inside d s i t b):p= t∧ a= b:=by
  obtain ⟨q,hq⟩:=h₁.part
  obtain ⟨u,hu⟩:=h₂.part
  have ht:=h₁.lt
  have hp:=h₂.lt
  have hl:=h₁.le
  have hr:=h₂.le
  have he:dur d p= dur d t:=by
    rcases List.append_eq_append_iff.mp (hq.symm.trans hu) with ⟨r,rfl,hh⟩|⟨r,rfl,hh⟩
    · cases r with
      | nil => simp
      | cons c r =>
        have:=(List.cons.inj hh).1
        subst c
        rw [zJ,zK] at hp
        omega
    · cases r with
      | nil => simp
      | cons c r =>
        have:=(List.cons.inj hh).1
        subst c
        rw [zJ,zK] at ht
        omega
  have hu':=zhk h hq hu he
  subst t
  exact ⟨rfl,(List.cons.inj (List.append_cancel_left (hq.symm.trans hu))).1⟩
lemma zdy (d:ℕ) (s:Table m) (hi:0< i) (hs:i≤ dur d s) :
    ∃ p a,Inside d s i p a:=by
  induction s generalizing i with
  | nil => simp at hs; omega
  | cons a s ih =>
    rw [zK] at hs
    by_cases he:i≤ span d a
    · exact ⟨[],a,⟨s,rfl⟩,by simpa using hi,by simpa using he⟩
    obtain ⟨p,b,⟨⟨q,hq⟩,hl,hr⟩⟩:=ih (i:=i-span d a) (by omega) (by omega)
    exact ⟨a::p,b,⟨q,by rw [List.cons_append,hq]⟩,
      by rw [zK]; omega,by rw [zK]; omega⟩
end za.Scan
end
noncomputable section
namespace za.Scan
open zc.PowerWindows Finset Real
open scoped Classical
variable {m d B k H i:ℕ} {a:Frame m} {s t u p q:Table m} {κ x:ℝ}
def bill (d H:ℕ) (κ:ℝ) (s:Table m):=sInf {x | Route d H κ s x}
def offers (d H:ℕ) (κ:ℝ) (s:Table m) (i:ℕ):Set ℝ :=
  {x | ∃ p q,s= p++q∧ dur d p= i∧ Route d H κ p x}
def outgo (d H:ℕ) (κ:ℝ) (s:Table m) (i:ℕ):=sInf (offers d H κ s i)
def flow (d H:ℕ) (κ:ℝ) (s:Table m):=gain (outgo d H κ s)
lemma zda (d H:ℕ) (κ:ℝ) (s:Table m) :
    {x | Route d H κ s x}.Nonempty:=⟨_,Route.plain ..⟩
lemma zjh (hk:0≤κ) (d H:ℕ) (s:Table m) :
    0≤ bill d H κ s :=
  le_csInf (zda ..) (fun _ h => Route.nonneg h hk)
lemma Route.zfa (hr:Route d H κ s x) (hk:0≤κ):bill d H κ s≤ x :=
  csInf_le ⟨0,fun _ h => Route.nonneg h hk⟩ hr
lemma zjg (hp:Route d H κ s x) (hk:0≤κ) (p:Table m) :
    bill d H κ (p++s)≤ bill d H κ p+x:=by
  rw [← sub_le_iff_le_add]
  exact le_csInf (zda ..)
    (fun _ h => sub_le_iff_le_add.mpr ((Route.append h hp).zfa hk))
lemma zcz (h:Board d B k (p++q)) (H:ℕ) (κ:ℝ) :
    outgo d H κ (p++q) (dur d p)= bill d H κ p:=by
  unfold outgo bill
  congr 1
  ext x
  constructor
  · rintro ⟨s,t,he,ht,hg⟩
    exact zhk h he rfl ht ▸ hg
  · exact fun hr => ⟨p,q,rfl,rfl,hr⟩
lemma zdU (h:Board d B k s) (hk:0≤κ) (H:ℕ) :
    outgo d H κ s 0=0:=by
  have he:=zcz (p:=[]) (q:=s) h H κ
  rw [List.nil_append,zcg] at he
  exact he.trans (le_antisymm (Route.nil.zfa hk) (zjh hk ..))
lemma zap (d H:ℕ) (κ:ℝ) (s:Table m) (i:ℕ) :
    0≤ flow d H κ s i:=zlE ..
lemma zly (h:Board d B k s) (hk:0≤κ) (H:ℕ) :
    bill d H κ s≤ mass (flow d H κ s) 0 (dur d s):=by
  have he:=zcz (p:=s) (q:=[]) (by simpa using h:Board d B k (s++[])) H κ
  rw [List.append_nil] at he
  exact he.ge.trans (znm (zdU h hk H) _)
lemma zgh (h:Board d B k ((p++s)++q)) (hk:0≤κ)
    (hi:0< flow d H κ ((p++s)++q) (dur d (p++s))) (hr:Route d H κ s x) :
    mass (flow d H κ ((p++s)++q)) (dur d p) (dur d (p++s))≤ x:=by
  refine znn (by rw [zJ]; omega) hi ?_
  rw [zcz h]
  have he:Board d B k (p++(s++q)):=by rwa [← List.append_assoc]
  rw [List.append_assoc,zcz he]
  exact zjg hr hk p
lemma zaB (h:Board d B k s) (hk:0≤κ)
    (hf:0< flow d H κ s i) :
    ∃ p a q,s= p++a::q∧ i= dur d p+span d a:=by
  have hp:0< outgo d H κ s i:=by
    have he:=zhA hf
    have hl:0≤ running (outgo d H κ s) (i-1) :=
      (zdU h hk H).ge.trans ((zdD _ 0).trans (zhB _ (Nat.zero_le _)))
    unfold flow gain at hf
    rw [he] at hf
    exact hl.trans_lt (sub_pos.mp hf)
  have hn: (offers d H κ s i).Nonempty:=by
    by_contra he
    rw [outgo,Set.not_nonempty_iff_eq_empty.mp he,Real.sInf_empty] at hp
    exact lt_irrefl _ hp
  obtain ⟨x,p,q,rfl,rfl,_⟩:=hn
  cases p using List.reverseRecOn with
  | nil =>
    rw [zcg,zdU h hk H] at hp
    exact (lt_irrefl _ hp).elim
  | append_singleton p a =>
    exact ⟨p,a,q,by simp,by simp⟩
end za.Scan
end
noncomputable section
namespace za.Scan
open za.Raw (zad pays)
open zc.PowerWindows Finset Real
open scoped Classical
variable {m d B k H i:ℕ} {a:Frame m} {s t p q:Table m} {κ:ℝ}
lemma zbu (h:Proper d B k a) (H:ℕ) :
    bump d H a≤ span d a∧ bump d H a≤ B:=by
  unfold bump
  split
  · exact ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩
  next hl =>
    have ht:=h.small (Bool.eq_false_iff.mpr hl)
    unfold zad
    split
    · exact ⟨le_rfl,Nat.cast_le.mpr ht⟩
    exact ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩
lemma zfe (h:0< bump d H a) :
    a.long= false∧ H≤ span d a∧13*span d a≤50*a.c.sum:=by
  unfold bump at h
  split at h
  · exact (lt_irrefl _ h).elim
  next hl =>
    unfold zad at h
    split at h
    next he => exact ⟨Bool.eq_false_iff.mpr hl,he⟩
    exact (lt_irrefl _ h).elim
lemma zet (h:Board d B k (p++a::q)) (hk:0≤κ) (H:ℕ) :
    mass (flow d H κ (p++a::q)) (dur d p) (dur d p+span d a)≤ bump d H a:=by
  by_cases he:0< flow d H κ (p++a::q) (dur d p+span d a)
  · have hb:Board d B k ((p++[a])++q):=by simpa using h
    have hi:0< flow d H κ ((p++[a])++q) (dur d (p++[a])):=by simpa using he
    simpa using zgh hb hk hi (Route.single d H κ a)
  refine le_trans ?_ (zff ..)
  apply le_of_eq
  unfold mass
  apply sum_eq_zero
  intro i hi
  by_contra hn
  have hh:=lt_of_le_of_ne (zap d H κ (p++a::q) i) (Ne.symm hn)
  obtain ⟨u,b,t,ht,hu⟩:=zaB h hk hh
  have ha:Inside d (p++a::q) i p a :=
    ⟨⟨q,rfl⟩,(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2⟩
  have hb:Inside d (p++a::q) i u b:=by
    have hs:Board d B k (u++b::t):=ht ▸ h
    exact ⟨⟨t,ht⟩,by rw [hu]; exact Nat.lt_add_of_pos_right hs.middle.pos,hu.le⟩
  obtain ⟨rfl,rfl⟩:=ha.unique h hb
  exact he (hu ▸ hh)
lemma zds (h:Board d B k (p++a::q)) (hk:0≤κ) (H:ℕ) :
    flow d H κ (p++a::q) (dur d p+span d a)≤ bump d H a :=
  (single_le_sum (f:=flow d H κ (p++a::q)) (fun _ _ => zap ..)
    (mem_Ioc.mpr ⟨Nat.lt_add_of_pos_right h.middle.pos,le_rfl⟩)).trans (zet h hk H)
lemma zlu (h:Board d B k s) (hk:0≤κ) (H i:ℕ) :
    flow d H κ s i≤ B:=by
  rcases (zap d H κ s i).eq_or_lt with hh|hh
  · exact hh.ge.trans (Nat.cast_nonneg _)
  obtain ⟨p,a,q,rfl,rfl⟩:=zaB h hk hh
  exact (zds h hk H).trans (zbu h.middle H).2
lemma zlw (h:Board d B k (p++s++q)) (hk:0≤κ) (H:ℕ) :
    mass (flow d H κ (p++s++q)) (dur d p) (dur d (p++s))≤ dur d s:=by
  induction s generalizing p with
  | nil => simp [mass]
  | cons a s ih =>
    have hh:Board d B k ((p++[a])++s++q):=by simpa using h
    have he:=ih (p:=p++[a]) hh
    have ha:Board d B k (p++a:: (s++q)):=by simpa using h
    have hu:=(zet ha hk H).trans (zbu ha.middle H).1
    have hd:dur d p+span d a≤ dur d (p++a::s):=by simp
    rw [← zF (Nat.le_add_right ..) hd,zK,Nat.cast_add]
    exact add_le_add (by simpa using hu) (by simpa using he)
end za.Scan
end
noncomputable section
namespace za.Scan
open za.Raw (age zah)
open zc.PowerWindows Finset Real
open scoped Classical
variable {m d B k H i:ℕ} {a:Frame m} {s p q:Table m} {κ:ℝ}
lemma zlz (h:Board d B k s) (hk:0≤κ) {b:ℕ}
    (hb:0< flow d H κ s b) (r:ℕ) (hr:r≤ b) :
    mass (flow d H κ s) (b-r) b≤(r:ℝ)+B:=by
  by_cases he:r=0
  · subst r; simp [mass]
  obtain ⟨u,f,q,rfl,rfl⟩:=zaB h hk hb
  let b:=dur d u+span d f
  have ht:b= dur d (u++[f]):=by simp [b]
  obtain ⟨p,a,⟨⟨t,hu⟩,hp,ha⟩⟩:=zdy d (u++[f]) (i:=b-r+1)
    (by omega) (by omega)
  have hh:Board d B k ((p++[a])++t++q):=by
    rw [List.append_assoc p [a] t,List.singleton_append,← hu]
    simpa using h
  have hh':Board d B k (p++a:: (t++q)):=by simpa using hh
  have hs:=(zet hh' hk H).trans (zbu hh'.middle H).2
  have hf:=zlw hh hk H
  have h₁:u++f::q= p++a:: (t++q):=by
    simpa using congrArg (fun l => l++q) hu
  have h₂:b= dur d p+span d a+dur d t:=by rw [ht,hu,zJ,zK]; omega
  have h₃:dur d t≤ r:=by omega
  change mass _ (b-r) b≤_
  rw [h₁,← zF (show b-r≤ dur d p+span d a by omega)
    (show dur d p+span d a≤ b by omega),add_comm (r:ℝ)]
  refine add_le_add ((zaV (fun _ => zap ..) (by omega) le_rfl).trans hs) ?_
  rw [h₂]
  exact le_trans (by simpa [add_assoc] using hf) (Nat.cast_le.mpr h₃)
def edge (d:ℕ) (s:Table m) (i:ℕ) (a:Frame m):Prop :=
  ∃ p,Inside d s i p a∧(i= dur d p+1∨ i= dur d p+span d a)
def pulse (d:ℕ) (s:Table m) (i:ℕ):ℝ :=
  if h:∃ a,edge d s i a then aux d h.choose else 0
lemma zar (d:ℕ) (s:Table m) (i:ℕ):0≤ pulse d s i:=by
  unfold pulse; split
  · exact zbU ..
  exact le_rfl
lemma zed (h:Board d B k s) (hi:Inside d s i p a) :
    pulse d s i =
      if i= dur d p+1∨ i= dur d p+span d a then aux d a else 0:=by
  unfold pulse
  split
  next he =>
    obtain ⟨t,ht,hj⟩:=he.choose_spec
    obtain ⟨rfl,hb⟩:=hi.unique h ht
    rw [if_pos (by rw [hb]; exact hj),hb]
  next he => rw [if_neg (fun hj => he ⟨a,p,hi,hj⟩)]
lemma zoT (h:Board d B k (p++a::q)) :
    pulse d (p++a::q) (dur d p+1)= aux d a:=by
  have hi:Inside d (p++a::q) (dur d p+1) p a :=
    ⟨⟨q,rfl⟩,Nat.lt_succ_self _,Nat.add_le_add_left h.middle.pos _⟩
  rw [zed h hi,if_pos (Or.inl rfl)]
lemma zcF (h:Board d B k (p++a::q)) :
    pulse d (p++a::q) (dur d p+span d a)= aux d a:=by
  have hi:Inside d (p++a::q) (dur d p+span d a) p a :=
    ⟨⟨q,rfl⟩,Nat.lt_add_of_pos_right h.middle.pos,le_rfl⟩
  rw [zed h hi,if_pos (Or.inr rfl)]
lemma Proper.zeX (h:Proper d B k a):1≤ aux d a:=by
  unfold aux
  split
  · exact zah _
  exact_mod_cast h.pos
lemma Proper.ziQ (_h:Proper d B k a): (span d a:ℝ)≤ exp (aux d a):=by
  unfold aux age
  split
  · exact (le_add_of_nonneg_left (zero_le_one: (0:ℝ)≤1)).trans
      ((exp_log (by positivity: (0:ℝ)<1+span d a)).symm.trans_le
        (exp_le_exp.mpr (le_add_of_nonneg_left zero_le_one)))
  · linarith only [add_one_le_exp (span d a)]
end za.Scan
end
noncomputable section
namespace za.Scan
open zc.PowerWindows Finset Real
open scoped Classical
variable {m d B k y:ℕ} {a:Frame m} {s p q:Table m}
lemma zoS (h:Board d B k (p++a::q)) :
    mass (pulse d (p++a::q)) (dur d p) (dur d p+span d a)≤2*aux d a:=by
  let A:=dur d p+1
  let C:=dur d p+span d a
  have hp:=h.middle.pos
  have he (i:ℕ) (hi:i∈ Ioc (dur d p) C) :
      pulse d (p++a::q) i≤(if i= A then aux d a else 0)+if i= C then aux d a else 0:=by
    have hh:Inside d (p++a::q) i p a :=
      ⟨⟨q,rfl⟩,(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2⟩
    rw [zed h hh]
    change (if i= A∨ i= C then _ else _)≤_
    have:=zbU d a
    split_ifs <;> first | omega | grind
  refine (sum_le_sum he).trans ?_
  have ha:A∈ Ioc (dur d p) C:=mem_Ioc.mpr
    ⟨Nat.lt_succ_self _,Nat.add_le_add_left hp _⟩
  have hc:C∈ Ioc (dur d p) C:=mem_Ioc.mpr ⟨Nat.lt_add_of_pos_right hp,le_rfl⟩
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',if_pos ha,if_pos hc,two_mul]
lemma zoR (h:Board d B k (p++s++q)) :
    mass (pulse d (p++s++q)) (dur d p) (dur d (p++s))≤2*za.Raw.mass (aux d) s:=by
  induction s generalizing p with
  | nil => simp [mass]
  | cons a s ih =>
    have hh:Board d B k ((p++[a])++s++q):=by simpa using h
    have ha:Board d B k (p++a:: (s++q)):=by simpa using h
    have hd:dur d p+span d a≤ dur d (p++a::s):=by simp
    rw [← zF (Nat.le_add_right ..) hd,za.Raw.zq,mul_add]
    exact add_le_add (by simpa using zoS ha) (by simpa using ih hh)
lemma zee (h:Board d B k s) :
    mass (pulse d s) 0 (dur d s)≤2*za.Raw.mass (aux d) s:=by
  simpa using zoR (p:=[]) (s:=s) (q:=[]) (by simpa using h:Board d B k ([]++s++[]))
def starts (d:ℕ) (p s:Table m) (y:ℕ):Prop :=
  ∀ u a v,s= u++a::v→ dur d (p++u)< y
lemma zoQ (h:Board d B k (p++s++q)) (hy:starts d p s y) :
    za.Raw.mass (aux d) s≤ mass (pulse d (p++s++q)) (dur d p) y:=by
  induction s generalizing p with
  | nil => exact zN (zar _ _) _ _
  | cons a s ih =>
    have hh:Board d B k ((p++[a])++s++q):=by simpa using h
    have ha:Board d B k (p++a:: (s++q)):=by simpa using h
    have hl:dur d p< y:=by simpa using hy [] a s rfl
    have hs:starts d (p++[a]) s y:=by
      intro u b v he
      simpa [add_assoc] using hy (a::u) b v (by rw [List.cons_append,he])
    rw [← zF (Nat.le_succ _) hl,za.Raw.zq]
    refine add_le_add ?_ ?_
    · rw [List.append_assoc,List.cons_append,← zoT ha]
      exact single_le_sum (f:=pulse d (p++a:: (s++q))) (fun _ _ => zar ..)
        (mem_Ioc.mpr ⟨Nat.lt_succ_self _,le_rfl⟩)
    · have he:=ih hh hs
      refine he.trans ?_
      simp only [List.append_assoc,List.cons_append]
      exact zaV (zar _ _) (by
        rw [zJ,zK,zcg,Nat.add_zero]
        exact Nat.add_le_add_left ha.middle.pos _) le_rfl
end za.Scan
end
noncomputable section
namespace za.Scan
open zc.PowerWindows Finset Real
open scoped Classical
variable {m d B k H x:ℕ} {a:Frame m} {s p q:Table m} {κ:ℝ}
def sites (d:ℕ) (s:Table m) :=
  (Ioc 0 (dur d s)).filter (fun i => 1≤ pulse d s i)
def zao (d:ℕ) (s:Table m) (i:ℕ) :=
  if i∈ sites d s then exp (pulse d s i) else 0
lemma zip (d:ℕ) (s:Table m) (i:ℕ):0≤ zao d s i:=by
  unfold zao; split <;> positivity
lemma zqy (d:ℕ) (s:Table m) :
    ∑ i∈ sites d s,pulse d s i≤ mass (pulse d s) 0 (dur d s) :=
  sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => zar ..)
lemma zkM (h:Board d B k (p++a::q)) :
    (span d a:ℝ)≤ zao d (p++a::q) (dur d p+span d a):=by
  have hp:=h.middle
  have hi:dur d p+span d a∈ sites d (p++a::q):=by
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.add_pos_right _ hp.pos,?_⟩,?_⟩
    · rw [zJ,zK]; omega
    · rw [zcF h]; exact hp.zeX
  rw [zao,if_pos hi,zcF h]
  exact hp.ziQ
lemma zrQ (h:Board d B k (p++q)) (hx:x≤ dur d p) :
    (dur d p:ℝ)-x≤ mass (zao d (p++q)) x (dur d p):=by
  induction p using List.reverseRecOn generalizing q with
  | nil => simp [mass]
  | append_singleton p a ih =>
    have hh:Board d B k (p++a::q):=by simpa using h
    simp only [zJ,zK,zcg,Nat.add_zero] at hx ⊢
    rw [List.append_assoc,List.singleton_append,Nat.cast_add]
    have he (y:ℕ) (hy:y< dur d p+span d a) :
        (span d a:ℝ)≤ mass (zao d (p++a::q)) y (dur d p+span d a) :=
      (zkM hh).trans (single_le_sum
        (f:=zao d (p++a::q)) (fun _ _ => zip ..)
        (mem_Ioc.mpr ⟨hy,le_rfl⟩))
    by_cases hp:x≤ dur d p
    · rw [← zF hp (Nat.le_add_right ..)]
      linarith only [ih hh hp,he _ (Nat.lt_add_of_pos_right hh.middle.pos)]
    rcases hx.eq_or_lt with hx|hx
    · rw [hx,Nat.cast_add,sub_self]
      exact zN (zip _ _) _ _
    · linarith only [he x hx,show (dur d p:ℝ)≤ x by exact_mod_cast le_of_not_ge hp]
lemma zmp (d x b:ℕ) (s:Table m) :
    mass (zao d s) x b =
      ∑ i∈ sites d s with i∈ Ioc x b,exp (pulse d s i):=by
  unfold mass zao
  rw [← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,inter_comm]
lemma zmK (h:Board d B k s) (hk:0≤κ) {b:ℕ}
    (hb:0< flow d H κ s b):LengthCover (pulse d s) (pulse d s) (sites d s) b:=by
  intro r hr
  refine le_add_of_nonneg_of_le (zN (zar _ _) _ _) ?_
  rw [← zmp]
  obtain ⟨p,a,q,hp,he⟩:=zaB h hk hb
  have ht:s=(p++[a])++q:=by simpa using hp
  have hr':b= dur d (p++[a]):=by simpa using he
  rw [ht,hr']
  have hh:=zrQ (show Board d B k ((p++[a])++q) from ht ▸ h)
    (Nat.sub_le (dur d (p++[a])) r)
  rw [Nat.cast_sub (by omega)] at hh
  linarith only [hh]
end za.Scan
end
noncomputable section
namespace za.Scan
open zc.PowerWindows Finset Real
open scoped Classical
variable {m d B k x y:ℕ} {a b:Frame m} {s p q u:Table m}
lemma zoH (d:ℕ) (h:p++[a]= q++b::u):dur d q≤ dur d p:=by
  rcases List.append_eq_append_iff.mp h with ⟨t,rfl,he⟩|⟨t,rfl,_⟩
  · have ht:=congrArg List.length he
    rw [List.length_singleton,List.length_append,List.length_cons] at ht
    rw [List.eq_nil_of_length_eq_zero (show t.length=0 by omega),List.append_nil]
  rw [zJ]; omega
lemma trim (d:ℕ) (s:Table m) (z:ℕ) (h:y≤ z+dur d s) :
    ∃ p q,s= p++q∧ y≤ z+dur d p ∧
      ∀ u a v,p= u++a::v→ z+dur d u< y:=by
  by_cases he:y≤ z
  · exact ⟨[],s,rfl,he.trans (Nat.le_add_right ..),fun _ _ _ hh => by simp at hh⟩
  obtain ⟨p,a,⟨⟨q,hq⟩,hl,hr⟩⟩ :=
    zdy d s (i:=y-z) (by omega) (by omega)
  exact ⟨p++[a],q,by simpa using hq,by simp; omega,fun u b v hu => by
    have:=zoH d hu
    omega⟩
lemma ziF (d:ℕ) (s:Table m) (hxy:x< y) (hy:y≤ dur d s) :
    ∃ p a C D,s= p ++ ((a::C)++D)∧ dur d p≤ x∧ x< dur d (p++[a]) ∧
      y≤ dur d (p++(a::C))∧ starts d (p++[a]) C y:=by
  obtain ⟨p,a,⟨⟨q,hq⟩,hl,hr⟩⟩:=zdy d s (i:=x+1) (by omega) (by omega)
  rw [hq,zJ,zK] at hy
  obtain ⟨C,D,he,h₁,h₂⟩:=trim d q (dur d p+span d a) (y:=y) (by omega)
  refine ⟨p,a,C,D,by rw [hq,he,List.cons_append],by omega,by simp; omega,?_,?_⟩
  · rw [zJ,zK]; omega
  intro u b v hu
  have ht:=h₂ _ _ _ hu
  simpa [add_assoc] using ht
lemma znx {C D:Table m}
    (h:Board d B k ((p++((a::C)++D))++q))
    (hx:x< dur d (p++[a])) (hy:starts d (p++[a]) C y) :
    za.Raw.mass (aux d) C≤ mass (pulse d ((p++((a::C)++D))++q)) x y:=by
  have hh:Board d B k ((p++[a])++C++(D++q)):=by simpa using h
  have he:=(zoQ hh hy).trans
    (zaV (zar _ _) hx.le le_rfl)
  simpa using he
lemma zpe (h:Proper d B k a) :
    2*a.c.sum≤ span d a+B:=by
  cases he:a.long with
  | true => exact (h.large he).upper.trans (Nat.le_add_right ..)
  | false =>
    have ht:a.c.sum≤ span d a:=h.fit.bound
    have hb:=h.small he
    omega
lemma zpd (h:Board d B k s) :
    2*(rank s:ℝ)≤ dur d s+za.Raw.mass (aux d) s:=by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [zcH,zK,za.Raw.zq,Nat.cast_add,Nat.cast_add]
    have hh:=ih h.tail
    cases he:a.long with
    | true =>
      have ha:2*(a.c.sum:ℝ)≤ span d a:=by exact_mod_cast (h.head.large he).upper
      linarith only [hh,ha,zbU d a]
    | false =>
      have ha: (a.c.sum:ℝ)≤ span d a:=by exact_mod_cast h.head.fit.bound
      rw [aux,if_neg (by simp [he])]
      linarith only [hh,ha]
end za.Scan
end
noncomputable section
namespace za.Scan
open zc.PowerWindows Finset Real
open scoped Classical
variable {m d B k H M t A u a₀:ℕ} {a:Frame m} {s p q C D:Table m} {κ:ℝ}
lemma zpK {T R:ℕ} (h:5+8*R≤5*T):room T R:=by
  unfold room
  apply le_of_pow_le_pow_left₀ (n:=5) (by decide) (Nat.zero_le _)
  rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm R 5,pow_mul 3]
  refine (Nat.mul_le_mul_left _ (pow_le_pow_left₀ (by decide: (0:ℕ)≤3^5)
    (by decide: (3:ℕ)^5≤2^8) R)).trans ?_
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by decide) (by omega)
lemma ziG (h:Board d B k ((a::C)++D))
    (ht:15*u≤ dur d (a::C)) (hd:dur d D≤ u)
    (hu:4≤ u) (hb:B≤ u)
    (hw:za.Raw.mass (aux d) C≤(u:ℝ)/16) :
    available d a C D:=by
  have ha:2*(a.c.sum:ℝ)≤ span d a+(B:ℝ):=by exact_mod_cast zpe h.left.head
  have hc:=zpd h.left.tail
  have hr: (rank D:ℝ)≤ u:=by exact_mod_cast h.right.zem.trans hd
  rw [zK] at ht
  have ht':15*(u:ℝ)≤ span d a+(dur d C:ℝ):=by exact_mod_cast ht
  apply zpK
  rw [zcH,zK]
  have hh: (5:ℝ)+8*(a.c.sum+(rank C:ℝ)+rank D)≤5*(span d a+(dur d C:ℝ)):=by
    linarith only [ha,hc,hr,ht',hw,show (B:ℝ)≤ u by exact_mod_cast hb,
      show (4:ℝ)≤ u by exact_mod_cast hu]
  exact_mod_cast hh
lemma zlt (h:Board d B k s) (hk:0≤κ)
    (hb:2*B≤ a₀) (ha:8≤ a₀) (ht:1≤ t) {b:ℕ}
    (hf:0< flow d H κ s b) :
    AnnulusCharge (flow d H κ s) (pulse d s) b a₀ M t κ:=by
  intro A hA r hr hr' u hu hu' hw
  have ht':r≤ t*r:=Nat.le_mul_of_pos_left _ ht
  have hh:2*r≥ A:=by
    exact_mod_cast (show (A:ℝ)≤2*r by linarith only [hr])
  have hs:4≤ u:=by omega
  have hb':B≤ u:=by omega
  obtain ⟨p,a,q,he,hz⟩:=zaB h hk hf
  let l:=p++[a]
  have he':s= l++q:=by simpa [l] using he
  have hl:dur d l= b:=by simpa [l] using hz.symm
  obtain ⟨p,a,C,D,hj,hx,hx',hy,hy'⟩:=ziF d l (x:=b-16*u) (y:=b-u)
    (by omega) (by omega)
  let U:=(a::C)++D
  have h₁:s=(p++U)++q:=by rw [he',hj]
  have h₂:Board d B k ((p++U)++q):=h₁ ▸ h
  have hw':=znx (C:=C) (D:=D) (a:=a) h₂ hx' hy'
  rw [← h₁] at hw'
  have hC:=hw'.trans hw
  have hC':za.Raw.mass (aux d) C≤(u:ℝ)/16:=by
    linarith only [hr,hC,show (r:ℝ)≤ u by exact_mod_cast ht'.trans hu]
  have h₃:dur d (p++U)= b:=hj ▸ hl
  have hD:dur d D≤ u:=by
    unfold U at h₃
    rw [← List.append_assoc,zJ] at h₃
    omega
  have hT:15*u≤ dur d (a::C):=by rw [zJ] at hy; omega
  have hg:=ziG (C:=C) (D:=D) (a:=a) h₂.left.right hT hD hs hb' hC'
  have hq':=zgh h₂ hk
    (by rw [← h₁,h₃]; exact hf:0< flow d H κ ((p++U)++q) (dur d (p++U)))
    (Route.link hg H κ)
  rw [← h₁,h₃] at hq'
  have hsmall:=zaV (zap d H κ s)
    (show dur d p≤ b-r by omega) (le_refl b)
  have hrate:=zpg (hD.trans (show u≤ ze M t*r by omega))
  rw [rateD,rateD,Nat.cast_mul,← mul_assoc] at hrate
  unfold crossCost rateD at hq'
  linarith only [hsmall,hq',hC,hrate,Nat.cast_nonneg (α:=ℝ) A]
end za.Scan
end
noncomputable section
namespace za.Scan
open zc.PowerWindows Finset Real
open scoped Classical
lemma zqh {a D:ℝ} (hD:0< D) (ha:65536*D≤ a) :
    2*D*a+2*D*a/1*exp (1/32*a/2)≤ exp (1/32*a):=by
  have hp:0< a:=lt_of_lt_of_le (by positivity) ha
  have hq:=pow_le_pow_left₀ (by positivity: (0:ℝ)≤ a/128)
    (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp (a/128))) 2
  rw [sq (exp _),← exp_add,show a/128+a/128=1/32*a/2 by ring] at hq
  let u:=exp (1/32*a/2)
  have hu:4*D*a≤ u:=by
    unfold u
    linarith only [hq,mul_le_mul_of_nonneg_right ha hp.le]
  have h₁:1≤ u:=one_le_exp_iff.mpr (by positivity)
  rw [show exp (1/32*a)= u*u by unfold u; rw [← exp_add]; ring_nf]
  linarith only [mul_le_mul_of_nonneg_right hu (zero_le_one.trans h₁),
    mul_le_mul_of_nonneg_left h₁ (mul_pos hD hp).le]
structure Seed (B:ℕ) (D κ:ℝ) (a M:ℕ) (J:Finset ℕ):Prop where
  big:8≤ a
  cover:2*B≤ a
  count:256*D≤ J.card
  many:64*D≤ M
  pos:M≠0
  start: (ze M 1:ℝ)≤ exp (1/32*a)
  slack:2*log (1+2*(ze M 1:ℝ))+κ<57*a/64
  nonempty:J.Nonempty
  seed:∀ j∈ J,a≤2^j
  large:∀ j∈ J,65536*D≤((2^j:ℕ):ℝ)
lemma zqg (B:ℕ) {D:ℝ} (hD:0< D) (κ:ℝ) :
    ∃ a M J,Seed B D κ a M J:=by
  obtain ⟨M,hM⟩:=exists_nat_gt (64*D)
  obtain ⟨n,hn⟩:=exists_nat_gt (256*D)
  let K:=ze M 1
  obtain ⟨a,ha⟩:=exists_nat_gt
    (max (max 8 (2*(B:ℝ))) (max (65536*D) (max (32*(K:ℝ)) (2*(2*log (1+2*(K:ℝ))+κ)))))
  simp only [max_lt_iff] at ha
  let J:=Ico a (a+n)
  have ht (j:ℕ) (hj:j∈ J):a≤2^j :=
    (mem_Ico.mp hj).1.trans Nat.lt_two_pow_self.le
  refine ⟨a,M,J,?_,?_,?_,hM.le,?_,?_,?_,?_,ht,?_⟩
  · exact_mod_cast ha.1.1.le
  · exact_mod_cast ha.1.2.le
  · rw [show J.card= n by simp [J]]
    exact hn.le
  · have hp:0< M:=Nat.cast_pos.mp (lt_trans (by positivity) hM)
    exact hp.ne'
  · have hp:32*(ze M 1:ℝ)< a:=ha.2.2.1
    linarith only [hp,add_one_le_exp (1/32*(a:ℝ))]
  · have hp:2*(2*log (1+2*(ze M 1:ℝ))+κ)< a:=ha.2.2.2
    linarith only [hp,ha.1.1]
  · exact ⟨a,mem_Ico.mpr ⟨le_rfl,Nat.lt_add_of_pos_right
      (Nat.cast_pos.mp (lt_trans (by positivity) hn))⟩⟩
  · intro j hj
    exact ha.2.1.le.trans (Nat.cast_le.mpr (ht j hj))
end za.Scan
end
noncomputable section
namespace za.Scan
open zc.PowerWindows Finset Real
open scoped Classical
def selected (μ:ℕ→ℝ) (E:Finset ℕ) (P N:ℕ) (C:ℝ):Prop :=
  ∀ b∈ E,0< b∧ b≤ N∧0<μ b∧ PowerAt μ P C b
def Screen (B:ℕ) (D κ:ℝ) (P:ℕ) (C:ℝ):Prop :=
  ∀ {m d k:ℕ} (s:Table m) (H:ℕ) (loss:ℝ),
    Board d B k s→0≤ loss→ mass (pulse d s) 0 (dur d s)≤ D*loss →
    ∃ E:Finset ℕ,selected (flow d H κ s) E P (dur d s) C ∧
      bill d H κ s-2*loss ≤ ∑ b∈ E,flow d H κ s b
lemma zqf (B:ℕ) {D κ:ℝ} (hD:0< D) (hk:0≤κ) :
    ∃ P C,2≤ P∧0< C∧ Screen B D κ P C:=by
  obtain ⟨a,M,J,h⟩:=zqg B hD κ
  obtain ⟨P,hP,C,hC,main⟩:=zli (B:=(B:ℝ))
    (by norm_num: (0:ℝ)<1/32) le_rfl hD zero_lt_one (Nat.cast_nonneg _)
    (by exact_mod_cast h.cover:2*(B:ℝ)≤ a) h.pos h.many (le_refl 1)
    h.start h.slack h.nonempty h.seed (fun j hj => zqh hD (h.large j hj))
  refine ⟨P,C,hP,hC,?_⟩
  intro m d k s H loss hs hl hb
  let μ:=flow d H κ s
  let S:=(Ioc 0 (dur d s)).filter (fun b => 0<μ b)
  have he: (8:ℝ)/(1/32)*(∑ i∈ sites d s,pulse d s i)≤ J.card*loss:=by
    linarith only [mul_le_mul_of_nonneg_right h.count hl,zqy d s,hb]
  have hm (i) (hi:i∈ S):=(mem_filter.mp hi).2
  obtain ⟨E,hE,_,h₁,h₂,_⟩:=main μ (pulse d s) (pulse d s) loss S (sites d s)
    (dur d s) (zap _ _ _ _) (zar _ _) (zlu hs hk H)
    (fun i hi => (mem_Ioc.mp (mem_filter.mp hi).1).2) (fun _ _ => zar ..)
    (fun _ hi => (mem_filter.mp hi).2) hb he
    (fun b h₃ => zlz hs hk (hm b h₃))
    (fun b h₃ => zmK hs hk (hm b h₃))
    (fun b h₃ => zlt hs hk h.cover h.big le_rfl (hm b h₃))
  refine ⟨E,?_,?_⟩
  · intro b hbe
    obtain ⟨h₃,h₄⟩:=mem_filter.mp (hE hbe)
    exact ⟨(mem_Ioc.mp h₃).1,(mem_Ioc.mp h₃).2,h₄,h₂ b hbe⟩
  · have ht : ∑ i∈ S,μ i= mass μ 0 (dur d s) :=
      sum_filter_of_ne (fun i _ hi => lt_of_le_of_ne
        (zap ..) (Ne.symm hi))
    rw [ht] at h₁
    exact (sub_le_sub_right (zly hs hk H) _).trans h₁
end za.Scan
end
noncomputable section
namespace za.Scan
open za.Raw (age zM zah zcs)
open zc.PowerWindows Finset Real
open scoped Classical
def far (E P:ℕ) (C ξ:ℝ):Prop :=
  ∀ t:ℕ,E< t→∀ x:ℝ,1≤ x→ t≤ C*x^P→ log (1+(t:ℝ))≤ξ*x
lemma zmY {x:ℝ} (hx:1≤ x):log x^2≤4*x:=by
  exact (pow_le_pow_left₀ (log_nonneg hx) (le_add_of_nonneg_left zero_le_one) 2).trans
    (zcs hx)
lemma zmE {C x:ℝ} {t P:ℕ} (hC:0< C) (hx:1≤ x)
    (ht:t≤ C*x^P) :
    log (1+(t:ℝ))^2≤(2*log (1+C)^2+8*(P:ℝ)^2)*x:=by
  have hp:0< x:=zero_lt_one.trans_le hx
  have he:1+(t:ℝ)≤(1+C)*x^P:=by linarith only [ht,one_le_pow₀ hx (n:=P)]
  have hl:=log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity),log_pow] at hl
  have hh:=pow_le_pow_left₀ (log_nonneg (by simp)) hl 2
  linarith only [hh,sq_nonneg (log (1+C)-P*log x),
    mul_le_mul_of_nonneg_left (zmY hx) (sq_nonneg (P:ℝ)),
    mul_le_mul_of_nonneg_left hx (sq_nonneg (log (1+C)))]
lemma zjC {P:ℕ} {C ξ:ℝ} (hC:0< C) (hξ:0<ξ)
    (J:ℝ) (L:ℕ) :
    ∃ G:ℕ,2*L+1≤ G∧ enough J (2^G)∧ far (2^G) P C ξ:=by
  let A:=2*log (1+C)^2+8*(P:ℝ)^2
  obtain ⟨G,hG⟩:=exists_nat_ge (max ((2*L+1:ℕ):ℝ) (max (512*J) (2*A/ξ)))
  obtain ⟨h₁,h₂,h₃⟩:=max_le_iff.mp hG |>.imp_right max_le_iff.mp
  refine ⟨G,by exact_mod_cast h₁,zkP h₂,?_⟩
  intro t ht x hx he
  have hu:=log_le_log (by positivity:0<(2:ℝ)^G)
    (by exact_mod_cast (show 2^G≤1+t by omega): (2:ℝ)^G≤1+t)
  rw [log_pow] at hu
  have hh:=(mul_le_mul_of_nonneg_left za.Full.zaF
    (Nat.cast_nonneg G)).trans hu
  have ha:A≤ log (1+(t:ℝ))*ξ:=by
    linarith only [(div_le_iff₀ hξ).mp h₃,mul_le_mul_of_nonneg_right hh hξ.le]
  have hp:0< log (1+(t:ℝ)):=log_pos (by
    have:=(show 0<(2:ℕ)^G by positivity).trans ht
    exact lt_add_of_pos_right _ (Nat.cast_pos.mpr this))
  apply le_of_mul_le_mul_left _ hp
  rw [← sq]
  exact (zmE hC hx he).trans ((mul_le_mul_of_nonneg_right ha
    (zero_le_one.trans hx)).trans_eq (mul_assoc ..))
variable {m d B k H i:ℕ} {s:Table m} {κ:ℝ}
lemma zlv (h:Board d B k s) (hk:0≤κ) (H i:ℕ) :
    flow d H κ s i≤ pulse d s i:=by
  rcases (zap d H κ s i).eq_or_lt with hh|hh
  · exact hh.ge.trans (zar ..)
  obtain ⟨p,a,q,rfl,rfl⟩:=zaB h hk hh
  have he:=zds h hk H
  have ht:=(zfe (hh.trans_le he)).1
  rw [zcF h,aux,if_neg (by simp [ht])]
  exact he.trans (zbu h.middle H).1
lemma zlx (h:Board d B k s) (hk:0≤κ) (H:ℕ) :
    mass (flow d H κ s) 0 (dur d s)≤ mass (pulse d s) 0 (dur d s) :=
  sum_le_sum (fun i _ => zlv h hk H i)
end za.Scan
end
noncomputable section
namespace za.Scan
open za.zf
open za.Raw (zb group width zbz zV)
open zc.PowerWindows zc.Cover Finset Real
open scoped Classical
variable {m d B k H P i b:ℕ} {a:Frame m} {s p q u:Table m}
  {κ C:ℝ} {w:Word} {e:zb} {E:Finset ℕ}
lemma zgs {c:zb} (hw:w∈ group d (c++e)) :
    ones (w.take (width d c))= c.sum:=by
  have he:=(zV (zbz hw c.length)).2.1
  rw [List.take_left] at he
  exact he
lemma zpN (hw:w∈ group d (zm (p++a::q)++e))
    (hb:13*span d a≤50*a.c.sum) :
    bad d w (dur d p) (dur d p+span d a):=by
  have h₁:ones (w.take (dur d p))= rank p:=by
    rw [zaL,List.append_assoc] at hw
    exact zgs hw
  have h₂:ones (w.take (dur d p+span d a))= rank p+a.c.sum:=by
    rw [zaL,zbv,← List.append_assoc,List.append_assoc] at hw
    have he:=zgs hw
    rw [za.Raw.zan,List.sum_append] at he
    exact he
  rw [bad,high,h₁,h₂,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  have hd:d∣ dur d p:=dvd_mul_left ..
  exact ⟨hd,dvd_add hd (dvd_mul_left ..),hb⟩
structure Chosen (d H:ℕ) (w:Word) (s:Table m) (μ:ℕ→ℝ) (b:ℕ)
    (p:Table m) (a:Frame m):Prop where
  part:∃ q,s= p++a::q
  time:b= dur d p+span d a
  small:a.long= false
  positive:0< span d a
  wide:H≤ span d a
  zl:μ b≤ span d a
  hit:bad d w (dur d p) b
lemma zoA (h:Board d B k s) (hk:0≤κ)
    (hw:w∈ group d (zm s++e)) (hf:0< flow d H κ s b) :
    ∃ p a,Chosen d H w s (flow d H κ s) b p a:=by
  obtain ⟨p,a,q,rfl,rfl⟩:=zaB h hk hf
  have hb:=zds h hk H
  obtain ⟨hs,hl,hn⟩:=zfe (hf.trans_le hb)
  exact ⟨p,a,⟨q,rfl⟩,rfl,hs,h.middle.pos,hl,hb.trans (zbu h.middle H).1,
    zpN hw hn⟩
lemma zqj (h:Board d B k s) (hk:0≤κ)
    (he:selected (flow d H κ s) E P (dur d s) C) :
    (E.card:ℝ)≤ mass (pulse d s) 0 (dur d s):=by
  have hs:E ⊆ Ioc 0 (dur d s):=fun b hb =>
    mem_Ioc.mpr ⟨(he b hb).1,(he b hb).2.1⟩
  have hl (b) (hb:b∈ E): (1:ℝ)≤ pulse d s b:=by
    obtain ⟨p,a,q,rfl,rfl⟩:=zaB h hk (he b hb).2.2.1
    rw [zcF h]
    exact h.middle.zeX
  simpa [mass] using (sum_le_sum hl).trans
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => zar ..))
lemma zqB (_h:Board d B k s) {t:Table m} (hp:s= p++q)
    (ht:s= u++a::t) (hl:dur d p< dur d u+span d a) :
    ∃ gap,u= p++gap:=by
  rcases List.append_eq_append_iff.mp (hp.symm.trans ht) with ⟨r,he,_⟩|⟨r,rfl,he⟩
  · exact ⟨_,he⟩
  cases r with
  | nil => exact ⟨[],by simp⟩
  | cons b r =>
    have:=(List.cons.inj he).1
    subst b
    rw [zJ,zK] at hl
    omega
end za.Scan
end
noncomputable section
namespace za.Scan
open za.zf
open za.Raw (age)
open zc.PowerWindows zc.Cover Finset Real
open scoped Classical
variable {m d H P E b:ℕ} {a:Frame m} {s p q u:Table m}
  {C ξ:ℝ} {w:Word} {μ:ℕ→ℝ}
lemma zgL (d E:ℕ) (s:Table m) :
    0≤ za.Raw.mass (light d E) s :=
  za.Raw.zN (fun _ _ => zcr ..)
lemma zeC (d:ℕ) (h:a∈ s):span d a≤ dur d s:=by
  induction s with
  | nil => simp at h
  | cons b s ih =>
    rw [zK]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right ..
    exact (ih h).trans (Nat.le_add_left ..)
lemma zlJ (a b:ℕ):logGap (a+b)≤ logGap a+logGap b:=by
  unfold logGap
  rw [← log_mul (by positivity) (by positivity),Nat.cast_add]
  exact log_le_log (by positivity)
    (by linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg b)])
lemma zmU (h:dur d s≤ E) :
    logGap (dur d s)≤ za.Raw.mass (light d E) s:=by
  induction s with
  | nil => simp [logGap]
  | cons a s ih =>
    have hh : ¬extreme d E a:=fun he => not_lt.mpr
      ((zeC d (show a∈ a::s from List.mem_cons_self)).trans h) he.2
    rw [zK] at h ⊢
    rw [za.Raw.zq,light,if_neg hh]
    exact (zlJ ..).trans (add_le_add (le_add_of_nonneg_left zero_le_one) (ih (by omega)))
lemma zlG (hd:far E P C ξ) (hξ:0≤ξ) (hm:∀ i,0≤μ i)
    (hp:PowerAt μ P C b) (ht:dur d s≤ b-dur d p) :
    logGap (dur d s)≤ za.Raw.mass (light d E) s+ξ*(1+mass μ (dur d p) b):=by
  rcases le_or_gt (dur d s) E with h|h
  · exact le_add_of_le_of_nonneg (zmU h)
      (mul_nonneg hξ (add_nonneg zero_le_one (zN hm ..)))
  exact le_add_of_nonneg_of_le (zgL ..)
    (hd _ h _ (le_add_of_nonneg_right (zN hm ..))
      ((Nat.cast_le.mpr ht).trans (hp _)))
lemma zqP (xs:Plan) (x l r:ℕ):stop x (xs++[(l,r)])= r:=by
  induction xs generalizing x with
  | nil => rfl
  | cons a s ih => exact ih _
lemma Chosen.legal (h:Chosen d H w s μ b (p++q) a) :
    Legal (bad d w) H (dur d p) b [(dur d (p++q),b)]:=by
  have he:=h.time
  have ht:=h.positive
  have hl:=h.wide
  exact ⟨by rw [zJ]; omega,by omega,by omega,h.hit,le_rfl⟩
lemma Chosen.cost (h:Chosen d H w s μ b (p++q) a)
    (hd:far E P C ξ) (hξ:0≤ξ) (hm:∀ i,0≤μ i)
    (hp:PowerAt μ P C b) :
    logGap (dur d (p++q)-dur d p)+logSegment (b-dur d (p++q)) ≤
      za.Raw.mass (light d E) q+light d E a+ξ*(1+mass μ (dur d p) b):=by
  have ht:dur d q≤ b-dur d p:=by rw [h.time,zJ]; omega
  have hh : ¬extreme d E a:=by simp [extreme,h.small]
  rw [h.time,Nat.add_sub_cancel_left,zJ,Nat.add_sub_cancel_left,
    light,if_neg hh]
  have hf:=zlG hd hξ hm hp ht
  rw [h.time,zJ] at hf
  unfold logSegment age
  linarith only [hf]
end za.Scan
end
noncomputable section
namespace za.Scan
open za.zf
open za.Raw (zb group)
open zc.PowerWindows zc.Cover Finset Real
open scoped Classical
variable {m d B k H P E b:ℕ} {a:Frame m} {s p q:Table m}
  {C ξ κ:ℝ} {w:Word} {μ:ℕ→ℝ} {S:Finset ℕ} {e:zb}
structure Draft (d H E:ℕ) (ξ:ℝ) (w:Word) (s:Table m) (μ:ℕ→ℝ)
    (S:Finset ℕ) (p:Table m) (xs:Plan):Prop where
  part:∃ q,s= p++q
  time:dur d p= S.sup id
  legal:Legal (bad d w) H 0 (dur d p) xs
  last:stop 0 xs= dur d p
  area : ∑ i∈ S,μ i≤(zt xs:ℝ)
  cost:price logSegment logGap 0 xs ≤
    za.Raw.mass (light d E) p+ξ*(S.card+mass μ 0 (dur d p))
lemma zkK (d H E:ℕ) (ξ:ℝ) (w:Word) (s:Table m) (μ:ℕ→ℝ) :
    Draft d H E ξ w s μ ∅ [] [] :=
  ⟨⟨s,rfl⟩,by simp,Nat.zero_le _,by simp [stop],by simp [zt],by simp [mass,price]⟩
lemma Draft.add {xs:Plan} (h:Draft d H E ξ w s μ S p xs)
    (hh:Chosen d H w s μ b (p++q) a) (hl:dur d p< b)
    (hf:far E P C ξ) (hξ:0≤ξ) (hm:∀ i,0≤μ i)
    (hp:PowerAt μ P C b) :
    ∃ u ys,Draft d H E ξ w s μ (insert b S) u ys:=by
  let u:=(p++q)++[a]
  let ys:=xs++[(dur d (p++q),b)]
  have hu:dur d u= b:=by simpa [u,add_assoc] using hh.time.symm
  have hb:b ∉ S:=fun ht => Nat.not_lt_of_ge
    (show b≤ dur d p by rw [h.time]; exact le_sup (f:=id) ht) hl
  obtain ⟨t,ht⟩:=hh.part
  refine ⟨u,ys,⟨t,by simpa [u] using ht⟩,?_,?_,?_,?_,?_⟩
  · rw [hu,sup_insert,id_eq,← h.time,sup_eq_left.mpr hl.le]
  · rw [hu]
    exact zmH h.legal hh.legal
  · rw [hu]; exact zqP ..
  · rw [sum_insert hb,add_comm]
    unfold ys
    rw [zkm,zt,zt,Nat.add_zero,hh.time,Nat.add_sub_cancel_left,Nat.cast_add]
    exact add_le_add h.area (by rw [← hh.time]; exact hh.zl)
  · have hc:=hh.cost hf hξ hm hp
    rw [hu,card_insert_of_notMem hb,Nat.cast_add,Nat.cast_one,
      ← zF (Nat.zero_le _) hl.le]
    unfold u ys
    rw [zoI,h.last,price,price,add_zero,za.Raw.zF,za.Raw.zF,
      za.Raw.zq,za.Raw.zbD]
    linarith only [h.cost,hc]
lemma zql (h:Board d B k s) (hk:0≤κ)
    (hw:w∈ group d (zm s++e))
    (hf:far E P C ξ) (hξ:0≤ξ)
    (he:selected (flow d H κ s) S P (dur d s) C) :
    ∃ p xs,Draft d H E ξ w s (flow d H κ s) S p xs:=by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨[],[],zkK ..⟩
  | insert b S hlt ih =>
    obtain ⟨p,xs,hp⟩:=ih (fun i hi => he i (mem_insert_of_mem hi))
    obtain ⟨hb,_,h₁,h₂⟩:=he b (mem_insert_self ..)
    obtain ⟨u,a,hu⟩:=zoA h hk hw h₁
    have hl:dur d p< b:=by rw [hp.time]; exact (Finset.sup_lt_iff hb).mpr hlt
    obtain ⟨q,hq⟩:=hp.part
    obtain ⟨t,ht⟩:=hu.part
    obtain ⟨gap,hg⟩:=zqB h hq ht (hl.trans_eq hu.time)
    subst u
    exact hp.add hu hl hf hξ (zap _ _ _ _) h₂
end za.Scan
end
noncomputable section
namespace za.Scan
open za.zf
open za.Raw (zb group width)
open zc.PowerWindows zc.Cover Finset Real
open scoped Classical
variable {m d B k H P E:ℕ} {s p:Table m} {C ξ κ D loss:ℝ}
  {w:Word} {e:zb} {S:Finset ℕ} {xs:Plan}
lemma Draft.uncut (h:Draft d H E ξ w s (flow d H κ s) S p xs)
    (hs:Board d B k s) (hk:0≤κ) (hξ:0≤ξ)
    (he:selected (flow d H κ s) S P (dur d s) C) (e:zb) :
    Legal (bad d w) H 0 (width d (zm s++e)) xs ∧
    price logSegment logGap 0 xs ≤
      za.Raw.mass (light d E) s+4*ξ*za.Raw.mass (aux d) s:=by
  have hc:=(zqj hs hk he).trans (zee hs)
  have hm:=(zlx hs hk H).trans (zee hs)
  obtain ⟨q,hq⟩:=h.part
  have ht:dur d p≤ dur d s:=by rw [hq,zJ]; omega
  have hl:za.Raw.mass (light d E) p≤ za.Raw.mass (light d E) s:=by
    rw [hq,za.Raw.zF]
    exact le_add_of_nonneg_right (zgL ..)
  have hu:=(zaV (zap d H κ s) le_rfl ht).trans hm
  refine ⟨zmI h.legal le_rfl (ht.trans ?_),?_⟩
  · rw [za.Raw.zan]
    exact Nat.le_add_right ..
  · linarith only [h.cost,hl,mul_le_mul_of_nonneg_left (add_le_add hc hu) hξ]
lemma Screen.plan (h:Screen B D κ P C) (hk:0≤κ)
    (hs:Board d B k s) (H:ℕ) (hw:w∈ group d (zm s++e))
    (hf:far E P C ξ) (hξ:0≤ξ) (hl:0≤ loss)
    (hm:2*za.Raw.mass (aux d) s≤ D*loss) :
    ∃ xs,Legal (bad d w) H 0 (width d (zm s++e)) xs ∧
      bill d H κ s-2*loss≤(zt xs:ℝ) ∧
      price logSegment logGap 0 xs ≤
        za.Raw.mass (light d E) s+4*ξ*za.Raw.mass (aux d) s:=by
  obtain ⟨F,hF,hb⟩:=h s H loss hs hl ((zee hs).trans hm)
  obtain ⟨p,xs,hp⟩:=zql hs hk hw hf hξ hF
  obtain ⟨hg,hc⟩:=hp.uncut hs hk hξ hF e
  exact ⟨xs,hg,hb.trans hp.area,hc⟩
end za.Scan
end
noncomputable section
namespace za.Raw
open za.zf za.zw za.zd za.Prefix Finset Real
open scoped Classical
variable {d H h j n:ℕ} {c:zb} {w:Word}
def zal (d:ℕ) (c:zb):Word :=
  if h:fits d c then (zcl h).choose else []
def view (d H:ℕ) (ε:ℝ) (c:zb):ℝ :=
  cover d H (width d c) ε (zal d c)
def reached (j h:ℕ) (c:zb):Prop :=
  (c.take h).sum≤ j∧ j< c.sum
def frequencies (j:ℕ):Finset (Ring3 (j+1)):=primitive j
lemma zoL {v:G j 1} (h:v∈ primitive j) :
    (3:G j 1)^j*v≠0:=(mem_filter.mp h).2
def sample (d j h:ℕ):Finset (zb × Ring3 (j+1)) :=
  ((book d (h+1)).filter (reached j h)) ×ˢ frequencies j
lemma zbK (hc:fits d c):zal d c∈ group d c:=by
  rw [zal,dif_pos hc]
  exact (zcl hc).choose_spec
lemma zrG (hw:w∈ group d c) (H:ℕ) (ε:ℝ) :
    view d H ε c= cover d H (width d c) ε w :=
  zkl (zgv (zbK (zV hw).2.2) hw _) _ _
lemma zht (hw:w∈ group d c):stopped d j h w↔ reached j h c:=by
  rw [stopped,reached,(zV (zbz hw h)).2.1,(zV hw).2.1]
lemma zhI (z:Word→ℝ)
    (hz:∀ u v:Word,u.length= n*d→ v.length= n*d →
        zaf d (n*d) u v→ z u= z v)
    (hc:c∈ book d n) (hw:w∈ group d c) :
    z w= z (zal d c):=by
  have hu:=zbK (zay hc)
  exact hz _ _ ((zV hw).1.trans (zX hc))
    ((zV hu).1.trans (zX hc)) (zgv hw hu _)
lemma zrF (d H n:ℕ) (ε x:ℝ) (z:Word→ℝ)
    (hz:∀ u v:Word,u.length= n*d→ v.length= n*d →
        zaf d (n*d) u v→ z u= z v) :
    trial (n*d) (fun w => |z w| * mark (x≤ cover d H (n*d) ε w)) =
      ∑ c∈ book d n,pay d c*(|z (zal d c)| * mark (x≤ view d H ε c)):=by
  apply zim
  intro c hc w hw
  rw [zhI z hz hc hw,zrG hw,zX hc]
lemma zps (hr:reached j h c) (hc:c.length= h+1)
    {a b:zb} (he:c= a++b) (hb:b ≠ []):a.sum≤ j:=by
  have hh:=List.length_pos_iff.mpr hb
  rw [he,List.length_append] at hc
  have ha:a.length≤ h:=by omega
  exact le_trans (by rw [he,List.take_append,List.take_of_length_le ha,List.sum_append]
                     exact Nat.le_add_right .. : a.sum≤(c.take h).sum) hr.1
lemma zcM {v:Ring3 (j+1)} :
    (c,v)∈ sample d j h↔ c∈ book d (h+1)∧ reached j h c∧ v∈ frequencies j:=by
  rw [sample,mem_product,mem_filter,and_assoc]
lemma zhC {v:Ring3 (j+1)} (hh: (c,v)∈ sample d j h):Halt d c v:=by
  obtain ⟨hc,hr,hv⟩:=zcM.mp hh
  obtain ⟨he,hf⟩:=zB.mp hc
  refine ⟨hf,zgD hr.2 _ _,?_,List.ne_nil_of_length_pos (by omega)⟩
  intro a b h₁ h₂ hx
  have ha:=zps hr he h₁ h₂
  have hy: (3:Ring3 (j+1))^a.sum*v=0:=by
    rw [← zC (width d a),show advance (width d a) a.sum v=0 from hx,mul_zero]
  have hu: (3:Ring3 (j+1))^j*v≠0:=zoL hv
  apply hu
  have hz:=congrArg (fun t => (3:Ring3 (j+1))^t*v) (Nat.sub_add_cancel ha)
  rw [← hz,pow_add (3:Ring3 (j+1)) (j-a.sum) a.sum,mul_assoc,hy,mul_zero]
end za.Raw
end
noncomputable section
namespace za.Scan
open za.zf
open za.Raw (zb group view width zal zbK fits)
open zc.Cover Finset Real
open scoped Classical
def Geometry (B E:ℕ) (κ ε ζ U:ℝ):Prop :=
  ∀ {m d k:ℕ} (s:Table m) (H:ℕ) (e:zb) (work:ℝ),Board d B k s →
    fits d (zm s++e)→0≤ work →
    za.Raw.mass (aux d) s≤ U*work →
    za.Raw.mass (light d E) s≤ε*ζ/4*work →
    ζ*work≤ bill d H κ s→ζ/2*work≤ view d H ε (zm s++e)
variable {B E P:ℕ} {κ ε ζ U C:ℝ}
lemma geometry (hk:0≤κ) (hε:0<ε) (hζ:0<ζ) (hU:0< U)
    (hs:Screen B (8*U/ζ) κ P C) (hf:far E P C (ε*ζ/(16*U))) :
    Geometry B E κ ε ζ U:=by
  intro m d k s H e work hb hfit hw hu hl hbill
  have hm:2*za.Raw.mass (aux d) s≤(8*U/ζ)*(ζ/4*work):=by
    rw [show 8*U/ζ*(ζ/4*work)=2*(U*work) by field_simp; ring]
    exact mul_le_mul_of_nonneg_left hu (by norm_num)
  have he:0≤ε*ζ/(16*U):=by positivity
  obtain ⟨xs,hlegal,harea,hprice⟩:=hs.plan hk hb H (zbK hfit) hf he
    (by positivity:0≤ζ/4*work) hm
  have ha:ζ/2*work≤(zt xs:ℝ):=by linarith only [hbill,harea]
  have hp:price logSegment logGap 0 xs≤ε*zt xs:=by
    have h₁:=mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num: (0:ℝ)≤4) he)
    rw [show 4*(ε*ζ/(16*U))*(U*work)=ε*ζ/4*work by field_simp; ring] at h₁
    linarith only [hprice,h₁,hl,mul_le_mul_of_nonneg_left ha hε.le]
  have hi:=zgF (ok:=bad d (zal d (zm s++e))) (seg:=logSegment)
    (gap:=logGap) (ε:=ε) (H:=H) (xs:=xs) (a:=0) (b:=width d (zm s++e)) ⟨hlegal,hp⟩
  exact ha.trans (Nat.cast_le.mpr hi)
lemma zlL (B L:ℕ) (J:ℝ) (hk:0≤κ)
    (hε:0<ε) (hζ:0<ζ) (hU:0< U) :
    ∃ G:ℕ,2*L+1≤ G∧ enough J (2^G)∧ Geometry B (2^G) κ ε ζ U:=by
  obtain ⟨P,_,C,hC,hs⟩:=zqf B (by positivity:0<8*U/ζ) hk
  obtain ⟨G,hl,he,hf⟩:=zjC (P:=P) hC (by positivity:0<ε*ζ/(16*U)) J L
  exact ⟨G,hl,he,geometry hk hε hζ hU hs hf⟩
end za.Scan
end
noncomputable section
namespace za.Scan
open za.Raw
open za.zd (Ring3)
open Real
open scoped Classical
def zi (d:ℕ) (η:ℝ):=η/(4*scale d)
def limit (d H:ℕ) (ε η:ℝ) :=
  min 1 (min (η/(4*tariff d H)) (ε*zi d η/4))
def amount (B:ℕ):ℝ:=2+B
def stage (m d H B k:ℕ) (J:ℝ):Class m :=
  cat d (grammar m d H B k J) (zam m d)
structure zaZ (d B k E:ℕ) (J K ε η:ℝ):Prop where
  rules:Rules d B k K J
  high:enough J E
  geometry:Geometry B E (joint B J) ε (zi d η) (amount B)
structure Ready (d H B E k:ℕ) (ε η work:ℝ) {m:ℕ}
    (s:Table m) (v w:Ring3 m) (e:zb):Prop where
  linked:Linked d B k v s w
  last:Last d w e
  rank:za.Scan.rank s≤ m
  positive:0≤ work
  fees:mass Frame.fee s≤η/4*work
  logs:mass (light d E) s≤ limit d H ε η*work
  pulse:mass (aux d) s≤ amount B*work
variable {m d H k k₀ B E:ℕ} {J K ε η work:ℝ} {s:Table m}
  {v w:Ring3 m} {e:zb}
lemma zcQ (d:ℕ) (hη:0<η):0< zi d η :=
  div_pos hη (mul_pos (by norm_num) (zhE d))
lemma zib (d H:ℕ):0< tariff d H:=lt_of_lt_of_le (by norm_num) (zcR ..)
lemma zdI (d H:ℕ) (hε:0<ε) (hη:0<η):0< limit d H ε η :=
  lt_min zero_lt_one (lt_min (div_pos hη (mul_pos (by norm_num) (zib ..)))
    (div_pos (mul_pos hε (zcQ _ hη)) (by norm_num)))
lemma zjd (d H E:ℕ) (s:Table m) :
    mass (base d H E) s= mass Frame.fee s+tariff d H*mass (light d E) s:=by
  induction s with
  | nil => simp
  | cons a s ih => rw [zq,zq,zq,base,ih]; ring
lemma Ready.zje (h:Ready d H B E k ε η work s v w e) :
    mass (base d H E) s≤η/2*work:=by
  have ht:=zib d H
  have hl:limit d H ε η≤η/(4*tariff d H):=(min_le_right ..).trans (min_le_left ..)
  have he:=mul_le_mul_of_nonneg_left
    (h.logs.trans (mul_le_mul_of_nonneg_right hl h.positive)) ht.le
  rw [← mul_assoc (tariff d H),show tariff d H*(η/(4*tariff d H))=η/4 by field_simp] at he
  rw [zjd]
  linarith only [h.fees,he]
lemma zaZ.recover (h:zaZ d B k E J K ε η) (hη:0<η)
    (hr:Ready d H B E k ε η work s v w e)
    (hl:view d H ε (zm s++e)< zi d η/2*work) :
    ∃ z,stage m d H B k J (zm s++e) v z∧ z≤η*work:=by
  have hc:limit d H ε η≤ε*zi d η/4:=(min_le_right ..).trans (min_le_right ..)
  have hf:fits d (zm s++e):=zaN.mpr ⟨hr.linked.fit,hr.last.fit⟩
  have ht:bill d H (joint B J) s< zi d η*work:=by
    apply lt_of_not_ge
    intro hn
    exact (not_le.mpr hl) (h.geometry s H e work ⟨hr.linked.all⟩ hf hr.positive hr.pulse
      (hr.logs.trans (mul_le_mul_of_nonneg_right hc hr.positive)) hn)
  obtain ⟨x,hx,he⟩:=exists_lt_of_csInf_lt (zda ..) ht
  obtain ⟨z,hz,hz'⟩:=Route.recover hx h.rules h.high hr.linked hr.rank
  have hu:zam m d e w 0:=⟨hr.last.fit,hr.last.openRun,hr.last.ending,
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num)⟩
  refine ⟨z,⟨zm s,e,z,0,rfl,(add_zero _).symm,hz,by rw [hr.linked.exit]; exact hu⟩,?_⟩
  have h₁:=zhE d
  have h₂:=mul_le_mul_of_nonneg_left he.le h₁.le
  rw [← mul_assoc (scale d),zi,show scale d*(η/(4*scale d))=η/4 by field_simp] at h₂
  linarith only [hz',hr.zje,h₂,mul_nonneg hη.le hr.positive]
lemma zaZ.bound (h:zaZ d B k E J K ε η)
    (hd:1024≤ d) (m H:ℕ) :
    Bound d power (stage m d H B k J) (K*2*2^d):=by
  have ht:Bound d power (zam m d) (2^d):=by
    simpa using (zic hd m).zaY le_rfl zaI.le (t:=0)
      (Q:=zam m d) (fun _ _ z hh => ⟨z,hh,by simp⟩)
  exact (h.rules.zlR m H).append ht
lemma zoa (hd:zI d k₀) (hb:d+4≤ B) (hk:k₀≤ k)
    (hε:0<ε) (hη:0<η) (L:ℕ) :
    ∃ (G:ℕ) (J K:ℝ),2*L+1≤ G∧ zaZ d B k (2^G) J K ε η:=by
  obtain ⟨K,J,hr⟩:=zpS hd hb hk
  obtain ⟨G,hl,he,hg⟩:=zlL B L J hr.zdz hε (zcQ d hη)
    (by unfold amount; positivity:0< amount B)
  exact ⟨G,J,K,hl,hr,he,hg⟩
end za.Scan
end
noncomputable section
namespace za.Group
open za.Raw za.Scan za.Full Real
open scoped Classical
def zQ (L:ℕ):=(2:ℕ)^L*2^L
def bulk (d L:ℕ):=zQ L*d
def fixed (L:ℕ):=6*(L:ℝ)
structure Sized (d k:ℕ) (ν:ℝ) (L:ℕ):Prop where
  pos:1≤ L
  wide:d≤ L
  eligible:64*2^k≤ L
  large:8*(d+4)≤2^L
  cheap:fixed L≤(ν/4)*2^L
variable {d k L n:ℕ} {ν:ℝ}
lemma zbW (L:ℕ):0< zQ L:=by unfold zQ; positivity
lemma zaO (L:ℕ):0≤ fixed L:=by unfold fixed; positivity
lemma zqM (hn:4≤ n):n^2≤2^n:=by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ (2:ℕ)]
    nlinarith only [ih,h]
lemma zqz (d k:ℕ) (hν:0<ν) :
    ∃ L₀,∀ L≥ L₀,Sized d k ν L:=by
  obtain ⟨n,hn⟩:=exists_nat_ge (24/ν)
  refine ⟨n+64*2^k+8*(d+4),?_⟩
  intro L hL
  have hp:L<2^L:=Nat.lt_two_pow_self
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  have ht:=(div_le_iff₀ hν).mp (hn.trans
    (Nat.cast_le.mpr (show n≤ L by omega)))
  have hu: (L:ℝ)^2≤2^L:=by exact_mod_cast zqM (show 4≤ L by omega)
  unfold fixed
  linarith only [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg L),
    mul_le_mul_of_nonneg_left hu hν.le]
lemma Sized.zO (h:Sized d k ν L) :
    za.Raw.zO k≤2^L:=pow_le_pow_right₀ (by decide) h.eligible
lemma Sized.big (h:Sized d k ν L) (hd:0< d):d+4≤ bulk d L:=by
  have he:=h.large
  have ht:2^L≤ zQ L :=
    Nat.le_mul_of_pos_right _ (by positivity:0<(2:ℕ)^L)
  exact (show d+4≤ zQ L by omega).trans (Nat.le_mul_of_pos_right _ hd)
lemma Sized.age (h:Sized d k ν L):za.Raw.age (bulk d L)≤ fixed L:=by
  have ht:d≤2^L:=h.wide.trans Nat.lt_two_pow_self.le
  have hu:bulk d L≤2^(L+L+L):=by
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul_left _ ht
  have hh:1+(bulk d L:ℝ)≤2^(L+L+L+1):=by
    have he:1≤2^(L+L+L):=Nat.one_le_pow _ _ (by decide)
    exact_mod_cast (show 1+bulk d L≤2^(L+L+L+1) by rw [pow_succ]; omega)
  have he:=log_le_log (by positivity) hh
  rw [log_pow,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_one] at he
  have hp: (1:ℝ)≤ L:=by exact_mod_cast h.pos
  unfold za.Raw.age fixed
  linarith only [he,hp,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (by norm_num: (0:ℝ)<2)) (show 0≤(L:ℝ)+L+L+1 by positivity)]
lemma Sized.bill (h:Sized d k ν L) :
    fixed L/(zQ L:ℝ)*2^L≤ν/4:=by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast zbW L),zQ,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.cheap (by positivity)
end za.Group
end
noncomputable section
namespace za.Group
open za.Raw za.Scan za.Full Finset Real
open scoped Classical
def levels (L₀:ℕ) (G:ℕ→ℕ):ℕ→ℕ
  | 0 => L₀
  | i+1 => G (levels L₀ G i)
def residual (L t:ℕ):ℝ:=if 2^L< t then fixed L else 0
def mid (L G t:ℕ):ℝ:=if 2^L< t∧ t≤2^G then age t else 0
def load {m:ℕ} (L G:ℕ) (a:zr m) :=
  residual L a.b.t+mid L G a.b.t
structure Ladder (l:ℕ→ℕ):Prop where
  grow:∀ i,2*l i+1≤ l (i+1)
variable {m n L G t:ℕ} {l:ℕ→ℕ}
lemma zpB (L t:ℕ):0≤ residual L t:=by
  unfold residual; split
  · exact zaO _
  exact le_rfl
lemma znv (L G t:ℕ):0≤ mid L G t:=by
  unfold mid; split
  · exact (zM _).le
  exact le_rfl
lemma zgM (L G:ℕ) (a:zr m):0≤ load L G a :=
  add_nonneg (zpB ..) (znv ..)
lemma zmZ (ht:2^L< t):fixed L≤12*age t:=by
  have hh:=log_le_log (by positivity: (0:ℝ)<2^L)
    (show (2:ℝ)^L≤1+t by exact_mod_cast (show 2^L≤1+t by omega))
  rw [log_pow] at hh
  unfold fixed age
  linarith only [hh,mul_le_mul_of_nonneg_left zaF (Nat.cast_nonneg L)]
lemma Ladder.mono (h:Ladder l):Monotone l:=by
  apply monotone_nat_of_le_succ
  intro i
  have:=h.grow i
  omega
lemma Ladder.fees (h:Ladder l) (n:ℕ) :
    ∑ i∈ range n,fixed (l i)≤ fixed (l n):=by
  induction n with
  | zero => rw [range_zero,sum_empty]; exact zaO _
  | succ n ih =>
    rw [sum_range_succ]
    have hg:2*(l n:ℝ)+1≤ l (n+1):=by exact_mod_cast h.grow n
    unfold fixed at *
    linarith only [ih,hg]
lemma Ladder.zpC (h:Ladder l) (t n:ℕ) :
    ∑ i∈ range n,residual (l i) t≤24*age t:=by
  induction n with
  | zero => rw [range_zero,sum_empty]; exact mul_nonneg (by norm_num) (zM _).le
  | succ n ih =>
    rw [sum_range_succ]
    by_cases ht:2^(l n)< t
    · have he : ∑ i∈ range n,residual (l i) t≤ fixed (l n):=by
        refine le_trans (sum_le_sum (fun i _ => ?_)) (h.fees n)
        unfold residual
        split
        · exact le_rfl
        exact zaO _
      have hh:residual (l n) t= fixed (l n):=if_pos ht
      rw [hh]
      linarith only [he,zmZ ht]
    · rw [show residual (l n) t=0 from if_neg ht,add_zero]; exact ih
lemma Ladder.znw (h:Ladder l) (t n:ℕ) :
    ∑ i∈ range n,mid (l i) (l (i+1)) t≤ age t:=by
  induction n with
  | zero => rw [range_zero,sum_empty]; exact (zM _).le
  | succ n ih =>
    rw [sum_range_succ]
    by_cases ht:2^(l n)< t∧ t≤2^(l (n+1))
    · have he (i) (hi:i∈ range n):mid (l i) (l (i+1)) t=0:=by
        have hg:=pow_le_pow_right₀ (by decide:1≤(2:ℕ))
          (h.mono (show i+1≤ n from mem_range.mp hi))
        exact if_neg (fun hh => (not_le.mpr ht.1) (hh.2.trans hg))
      rw [sum_eq_zero he,zero_add,mid,if_pos ht]
    · rw [show mid (l n) (l (n+1)) t=0 from if_neg ht,add_zero]; exact ih
lemma Ladder.total (h:Ladder l) (s:Trail m) (n:ℕ) :
    ∑ i∈ range n,mass (load (l i) (l (i+1))) s≤25*fuel s:=by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [zq,sum_add_distrib,zaC]
    have h₁ : ∑ i∈ range n,load (l i) (l (i+1)) a≤25*toll a.b:=by
      unfold load
      rw [sum_add_distrib]
      linarith only [h.znw a.b.t n,h.zpC a.b.t n,zbp a.b]
    linarith only [h₁,ih]
end za.Group
end
noncomputable section
namespace za.Group
open za.Raw za.Scan za.Full Finset Real
open scoped Classical
structure Menu (d k:ℕ) (ε η ν:ℝ) (N:ℕ) (l:ℕ→ℕ) (J K:ℕ→ℝ):Prop where
  ladder:Ladder l
  many:100≤ N*ν
  wide:∀ i,Sized d k ν (l i)
  options:∀ i,zaZ d (bulk d (l i)) k (2^l (i+1)) (J i) (K i) ε η
variable {m d H k k₀ N:ℕ} {ε η ν:ℝ} {l:ℕ→ℕ} {J K:ℕ→ℝ}
lemma znt (hd:zI d k₀) (hk:k₀≤ k) (hε:0<ε) (hη:0<η)
    (hν:0<ν):∃ N l J K,Menu d k ε η ν N l J K:=by
  obtain ⟨L₀,hL⟩:=zqz d k hν
  obtain ⟨N,hN⟩:=exists_nat_ge (100/ν)
  have hx (L:ℕ) (hl:L₀≤ L):=zoa hd ((hL L hl).big hd.pos) hk hε hη L
  choose! g p q hg using hx
  let l:=levels L₀ g
  have hl (i:ℕ):L₀≤ l i:=by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      change L₀≤ g (l i)
      have hh:=(hg _ ih).1
      omega
  refine ⟨N,l,fun i => p (l i),fun i => q (l i),⟨?_⟩,(div_le_iff₀ hν).mp hN,?_,?_⟩
  · exact fun i => (hg _ (hl i)).1
  · exact fun i => hL _ (hl i)
  · exact fun i => (hg _ (hl i)).2
lemma Menu.npos (h:Menu d k ε η ν N l J K):0< N:=by
  by_contra! he
  have hh:=h.many
  rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,zero_mul] at hh
  norm_num at hh
lemma Menu.pick (h:Menu d k ε η ν N l J K) (s:Trail m) :
    ∃ i:Fin N,mass (load (l i) (l (i.val+1))) s≤ν/4*fuel s:=by
  by_contra! hn
  have ht (i) (hi:i∈ range N):ν/4*fuel s< mass (load (l i) (l (i+1))) s :=
    hn ⟨i,mem_range.mp hi⟩
  have hh:=sum_lt_sum_of_nonempty (nonempty_range_iff.mpr h.npos.ne') ht
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  linarith only [hh,h.ladder.total s N,mul_le_mul_of_nonneg_right h.many (zaP s)]
lemma Menu.zlp (h:Menu d k ε η ν N l J K) (i:Fin N) :
    fixed (l i)≤ fixed (l N) :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.ladder.mono i.isLt.le)) (by norm_num)
end za.Group
end
noncomputable section
namespace za.Group
open za.Raw za.Scan za.Full Real
open za.zd (Ring3)
open scoped Classical
variable {m d k L E B:ℕ} {ν:ℝ} {s:Table m} {c e:zb} {v:Ring3 m}
def longAge (d:ℕ) (a:Frame m):=if a.long then age (span d a) else 0
def short (c:zb) (v:Ring3 m):Frame m:=⟨c,v,false,0⟩
def unitCost (L:ℕ):=fixed L/(zQ L:ℝ)
structure Chunks (d k L E:ℕ) (c:zb) (v:Ring3 m) (s:Table m):Prop where
  stream:Linked d (bulk d L) k v s (post d c v)
  zu:zm s= c
  fees:mass Frame.fee s=0
  longs:mass (longAge d) s=0
  lights:mass (light d E) s≤ fixed L+unitCost L*c.length
lemma zik (L:ℕ):0≤ unitCost L :=
  div_nonneg (zaO _) (Nat.cast_nonneg _)
lemma zhN (hd:0< d) (hc:fits d c) (hn:0< c.length)
    (hw:c.length≤ zQ L) (v:Ring3 m) (k:ℕ) :
    Proper d (bulk d L) k (short c v) :=
  ⟨hc,Nat.mul_pos hn hd,le_rfl,fun _ => Nat.mul_le_mul_right d hw,fun h => nomatch h⟩
lemma zhM (h:Sized d k ν L) (hw:c.length≤ zQ L)
    (v:Ring3 m) (E:ℕ) :
    light d E (short c v)≤ fixed L:=by
  have he : ¬extreme d E (short c v):=by simp [extreme,short]
  rw [light,if_neg he]
  exact (zeU (Nat.mul_le_mul_right d hw)).trans h.age
lemma Chunks.prepend (h:Sized d k ν L) (hd:0< d) (hc:fits d c)
    (hw:c.length= zQ L) (he:Chunks d k L E e (post d c v) s) :
    Chunks d k L E (c++e) v (short c v::s):=by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [zY]
    exact .cons (zhN hd hc (hw.symm ▸ zbW _) hw.le v k) he.stream
  · rw [zbv,he.zu]; rfl
  · simp [short,he.fees]
  · simp [short,longAge,he.longs]
  · rw [zq,List.length_append,hw,Nat.cast_add,mul_add]
    have hu:unitCost L*(zQ L:ℝ)= fixed L :=
      div_mul_cancel₀ _ (by exact_mod_cast (zbW L).ne')
    linarith only [he.lights,zhM h hw.le v E,hu]
lemma zfi (h:Sized d k ν L) (hd:0< d) (E:ℕ)
    {c:zb} (hc:fits d c) (v:Ring3 m) :
    ∃ s,Chunks d k L E c v s:=by
  by_cases he:c = []
  · subst c
    exact ⟨[],⟨by rw [zeb]; exact .nil _,rfl,rfl,rfl,by simpa using zaO L⟩⟩
  by_cases hw:c.length≤ zQ L
  · refine ⟨[short c v],.cons (zhN hd hc (List.length_pos_iff.mpr he) hw v k)
      (.nil _),by simp [short],by simp [short],by simp [short,longAge],?_⟩
    rw [zq,zbD,add_zero]
    exact le_add_of_le_of_nonneg (zhM h hw ..)
      (mul_nonneg (zik _) (Nat.cast_nonneg _))
  let p:=c.take (zQ L)
  let q:=c.drop (zQ L)
  have hp:p.length= zQ L:=by simp [p,min_eq_left (le_of_not_ge hw)]
  have hs:p++q= c:=List.take_append_drop ..
  obtain ⟨hp',hq⟩:=zaN.mp (show fits d (p++q) from hs.symm ▸ hc)
  obtain ⟨s,he⟩:=zfi h hd E hq (post d p v)
  exact ⟨_,hs ▸ Chunks.prepend h hd hp' hp he⟩
termination_by c.length
decreasing_by
  rw [List.length_drop]
  have:=zbW L
  omega
end za.Group
end
noncomputable section
namespace za.Group
open za.Raw za.Scan za.Full Real
open za.zd (Ring3)
open scoped Classical
variable {m d k L G:ℕ} {ν:ℝ} {s p:Trail m} {a:zr m}
  {v w:Ring3 m} {l:List Step} {y:ℝ}
def grand (L:ℕ) (a:zr m):=zn a.b∧2^L< a.b.t
def retain (a:zr m):Frame m:=⟨a.c,a.v,true,a.fee⟩
lemma zrs (h:Trace d l v (p++s) w) :
    ∃ u j,Trace d l v p u∧ j= revs p++l∧ Trace d j u s w:=by
  induction p generalizing v l with
  | nil => exact ⟨v,l,.nil _ _,rfl,h⟩
  | cons a p ih =>
    cases h with
    | cons ha he ht =>
      obtain ⟨u,j,hu,rfl,hj⟩:=ih ht
      exact ⟨u,_,.cons ha he hu,rfl,by simpa using hj⟩
lemma zrt (h:Trace d l v (a::s) w) :
    v= a.v∧ Checked d a∧ a.fee= rowFee (Lit a.b l) a.b.t ∧
    Trace d (a.b::l) (a.exit d) s w:=by
  cases h with
  | cons ha he ht => exact ⟨rfl,ha,he,ht⟩
lemma zgq (h:Sized d k ν L) (ha:grand L a):Eligible k a.b :=
  zci.mpr (h.zO.trans ha.2.le)
lemma zpG (h:Sized d k ν L) (hg:grand L a)
    (ha:Checked d a) (hf:a.fee= rowFee (Lit a.b l) a.b.t)
    (ht:Tape d (zg d a.v) l y) :
    Proper d (bulk d L) k (retain a):=by
  have hs:8*(d+4)≤ a.b.t:=h.large.trans hg.2.le
  have he:a.b.t= span d (retain a):=ha.time
  refine ⟨ha.fit,by omega,by change 0≤ a.fee; rw [hf]; exact zer ..,
    (by simp [retain]),ha'⟩
where
  ha': (retain a).long= true→ Large d k (retain a):=by
    intro _
    have hs:8*(d+4)≤ a.b.t:=h.large.trans hg.2.le
    have he:a.b.t= span d (retain a):=ha.time
    have hr:a.b.r=(retain a).c.sum:=ha.rank
    refine ⟨ha.canon,he ▸ hs,by rw [← he,← hr]; exact hg.1.1,
      by rw [← he,← hr]; exact hg.1.2,?_⟩
    rw [← he]
    change longRow m d k a.c a.v (a.fee-age a.b.t/256)
    rw [hf]
    exact zgQ _ _ _ _ _ ha.fit ha.canon.toOpenRun ha.time ha.rank
      (zgq h hg) hg.1 (by omega) ha.motion ht
lemma zpF (ha:Checked d a) (hg:grand L a) (G:ℕ) :
    fixed L+light d (2^G) (retain a)= load L G a:=by
  simp only [load,residual,↓reduceIte,mid,light,extreme,retain,span,
    ← ha.time,true_and,hg.2]
  split <;> split <;> first | rfl | omega
lemma zpD (ha:Checked d a) :
    longAge d (retain a)≤ toll a.b:=by
  change age (width d a.c)≤ toll a.b
  rw [← ha.time]
  exact zbp _
lemma zpE (h:Sized d k ν L) (ha:grand L a) :
    (retain a).fee= extra k a:=by rw [extra,if_pos (zgq h ha)]; rfl
lemma zqt (h:Trace d l v s w) (hs:∀ a∈ s,¬grand L a) :
    ((flat s).length:ℝ)≤2^L*fuel s:=by
  induction h with
  | nil => simp
  | @cons l a s w ha he ht ih =>
    have hd:0< d:=by
      by_contra! hn
      have hh:=ha.canon.stop
      simp [width,Nat.eq_zero_of_le_zero hn] at hh
    obtain ⟨h₁,h₂⟩:=List.forall_mem_cons.mp hs
    have hu: (a.c.length:ℝ)≤ a.b.t:=by
      rw [ha.time]
      exact_mod_cast zbS hd a.c
    have hg: (a.c.length:ℝ)≤2^L*toll a.b:=by
      by_cases hr:zn a.b
      · have hp:=le_of_not_gt (show ¬2^L< a.b.t from fun hh => h₁ ⟨hr,hh⟩)
        exact hu.trans ((show (a.b.t:ℝ)≤2^L by exact_mod_cast hp).trans
          (le_mul_of_one_le_right (by positivity) (zeJ _)))
      have hp: (a.b.t:ℝ)≤ toll a.b:=by
        rw [toll,if_neg hr]
        exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (zM _).le)
      exact (hu.trans hp).trans (le_mul_of_one_le_left (zaX _)
        (one_le_pow₀ (by norm_num)))
    rw [zaA,List.length_append,Nat.cast_add,zaC,mul_add]
    exact add_le_add hg (ih h₂)
end za.Group
end
noncomputable section
namespace za.Group
open za.Raw za.Scan za.Full Real
open za.zd (Ring3)
open scoped Classical
structure Assembled (d k L G:ℕ) (ν:ℝ) {m:ℕ} (v:Ring3 m)
    (s:Trail m) (w:Ring3 m) (t:Table m):Prop where
  stream:Linked d (bulk d L) k v t w
  zu:zm t= flat s
  fees:mass Frame.fee t≤ mass (extra k) s
  longs:mass (longAge d) t≤ fuel s
  lights:mass (light d (2^G)) t≤ fixed L+mass (load L G) s+ν/4*fuel s
variable {m d k L G:ℕ} {ν:ℝ} {p s:Trail m} {t:Table m} {a:zr m}
  {v w:Ring3 m} {l:List Step} {y:ℝ}
lemma zhL (h:Sized d k ν L) (hd:0< d)
    (ht:Trace d l v s w) (hs:∀ a∈ s,¬grand L a) (G:ℕ) :
    ∃ t,Linked d (bulk d L) k v t w∧ zm t= flat s ∧
      mass Frame.fee t=0∧ mass (longAge d) t=0 ∧
      mass (light d (2^G)) t≤ fixed L+ν/4*fuel s:=by
  obtain ⟨t,hu⟩:=zfi h hd (2^G) ht.fit v
  refine ⟨t,ht.exit ▸ hu.stream,hu.zu,hu.fees,hu.longs,hu.lights.trans
    (add_le_add le_rfl ?_)⟩
  have he:=mul_le_mul_of_nonneg_left (zqt ht hs) (zik L)
  rw [← mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_right h.bill (zaP _))
lemma ziB (h:Sized d k ν L) (hd:0< d) (ht:Trace d l v s w)
    (hs:∀ a∈ s,¬grand L a) (G:ℕ) :
    ∃ t,Assembled d k L G ν v s w t:=by
  obtain ⟨t,hu,he,hf,hg,hl⟩:=zhL h hd ht hs G
  exact ⟨t,hu,he,hf.trans_le (zN (ht.zfZ k)),
    hg.trans_le (zaP _),by
      linarith only [hl,zN (s:=s) (fun a _ => zgM L G a)]⟩
lemma extend (h:Sized d k ν L) (hd:0< d) (hν:0≤ν)
    (hp:Trace d l v p a.v) (hs:∀ b∈ p,¬grand L b)
    (ha:Checked d a) (hg:grand L a)
    (ho:Proper d (bulk d L) k (retain a))
    (ht:Assembled d k L G ν (a.exit d) s w t) :
    ∃ t,Assembled d k L G ν v (p++a::s) w t:=by
  obtain ⟨q,hq,he,hf,hc,hl⟩:=zhL h hd hp hs G
  refine ⟨q++retain a::t,hq.append (.cons ho ht.stream),?_,?_,?_,?_⟩
  · rw [zaL,zbv,he,ht.zu,zls,zaA]; rfl
  · rw [zF,zF,zq,zq,hf,zero_add,zpE h hg]
    exact le_add_of_nonneg_of_le (zN (hp.zfZ k)) (add_le_add le_rfl ht.fees)
  · rw [zF,zq,hc,zero_add,zgl,zaC]
    exact le_add_of_nonneg_of_le (zaP _) (add_le_add (zpD ha) ht.longs)
  · rw [zF,zq,zF,zq,zgl,zaC]
    linarith only [hl,ht.lights,zpF ha hg G,
      zN (s:=p) (fun a _ => zgM L G a),
      mul_nonneg hν (zaX a.b)]
lemma zll (L:ℕ) (s:Trail m) :
    (∀ a∈ s,¬grand L a) ∨
    ∃ p a q,s= p++a::q∧(∀ b∈ p,¬grand L b)∧ grand L a:=by
  induction s with
  | nil => simp
  | cons a s ih =>
    by_cases ha:grand L a
    · exact Or.inr ⟨[],a,s,rfl,by simp,ha⟩
    rcases ih with hs | ⟨p,b,q,hp,hq,hb⟩
    · exact Or.inl (List.forall_mem_cons.mpr ⟨ha,hs⟩)
    exact Or.inr ⟨a::p,b,q,by rw [List.cons_append,hp],
      List.forall_mem_cons.mpr ⟨ha,hq⟩,hb⟩
lemma assemble (h:Sized d k ν L) (hd:0< d) (hν:0≤ν) (G:ℕ)
    {v:Ring3 m} {l:List Step} {s:Trail m} (ht:Trace d l v s w)
    (hy:Tape d (zg d v) l y):∃ t,Assembled d k L G ν v s w t:=by
  rcases zll L s with hs | ⟨p,a,q,rfl,hs,hg⟩
  · exact ziB h hd ht hs G
  obtain ⟨u,j,hp,rfl,hq⟩:=zrs ht
  obtain ⟨rfl,ha,hf,hh⟩:=zrt hq
  have ho:=zpG h hg ha hf (hp.tape hy)
  obtain ⟨t,he⟩:=assemble h hd hν G hh (.cons ha.motion (hp.tape hy))
  exact extend h hd hν hp hs ha hg ho he
termination_by s.length
decreasing_by simp_all only [List.length_append,List.length_cons]; omega
end za.Group
end
noncomputable section
namespace za.Group
open za.Raw za.Scan za.Full Real
open za.zd (Ring3)
open scoped Classical
variable {m d H k k₀ B E N:ℕ} {ε η ν A:ℝ} {l:ℕ→ℕ}
  {J K:ℕ→ℝ} {t:Table m} {s:Trail m} {v w:Ring3 m} {e:zb}
lemma ziP (h:Board d B k t) (E:ℕ) :
    mass (aux d) t≤ mass (longAge d) t+B*mass (light d E) t:=by
  induction t with
  | nil => simp
  | cons a s ih =>
    have ht:=ih h.tail
    have ha:aux d a≤ longAge d a+B*light d E a:=by
      cases he:a.long with
      | true =>
        rw [aux,longAge,if_pos he,if_pos he]
        exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (zcr ..))
      | false =>
        have hh : ¬extreme d E a:=by simp [extreme,he]
        simp only [aux,longAge,he,Bool.false_eq_true,↓reduceIte,zero_add,light,if_neg hh]
        exact (Nat.cast_le.mpr (h.head.small he)).trans
          (le_mul_of_one_le_right (Nat.cast_nonneg _) (zah _))
    simp only [zq]
    linarith only [ha,ht]
structure Pad (d:ℕ) (η ν:ℝ) (L:ℕ) (A:ℝ):Prop where
  nonneg:0≤ A
  zam:fixed L≤ν*A
  missed:entryCost d (η/4)≤η/4*A
lemma zof (d L:ℕ) (hη:0<η) (hν:0<ν) :
    ∃ A,Pad d η ν L A:=by
  let A:=max 0 (max (fixed L/ν) (entryCost d (η/4)/(η/4)))
  refine ⟨A,le_max_left ..,?_,?_⟩
  · rw [mul_comm,← div_le_iff₀ hν]
    exact (le_max_left ..).trans (le_max_right ..)
  · rw [mul_comm,← div_le_iff₀ (by positivity:0<η/4)]
    exact (le_max_right ..).trans (le_max_right ..)
lemma zjD (k₀:ℕ) (hη:0<η) :
    ∃ k:ℕ,k₀≤ k∧48*33280/(2:ℝ)^k≤η/4/2:=by
  obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (48*33280/(η/4/2))
    (by norm_num: (1:ℝ)<2)
  refine ⟨max k₀ n,le_max_left ..,?_⟩
  rw [div_le_iff₀ (by positivity),mul_comm (η/4/2),← div_le_iff₀ (by positivity)]
  exact hn.le.trans (pow_le_pow_right₀ (by norm_num) (le_max_right ..))
lemma prepared (hd:0< d) (hε:0<ε) (hη:0<η)
    (hk:48*33280/(2:ℝ)^k≤η/4/2)
    (hm:Menu d k ε η (limit d H ε η) N l J K)
    (ha:Pad d η (limit d H ε η) (l N) A)
    (hj:zs d v s e w) :
    ∃ (i:Fin N) (t:Table m),zm t= flat s ∧
      Ready d H (bulk d (l i)) (2^l (i.val+1)) k ε η (total d s e+A) t v w e:=by
  let ν:=limit d H ε η
  have hν:0<ν:=zdI d H hε hη
  obtain ⟨i,hi⟩:=hm.pick s
  obtain ⟨t,ht⟩:=assemble (hm.wide i) hd hν.le (l (i.val+1)) hj.trace (.nil _)
  have hu:fuel s≤ total d s e:=le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hw:=add_nonneg (zbq d s e) ha.nonneg
  have hl:mass (light d (2^l (i.val+1))) t≤ limit d H ε η*(total d s e+A):=by
    linarith only [ht.lights,hi,(hm.zlp i).trans ha.zam,
      mul_le_mul_of_nonneg_left hu hν.le,mul_nonneg hν.le (zaP s)]
  refine ⟨i,t,ht.zu,ht.stream,hj.last,?_,hw,?_,hl,?_⟩
  · rw [rank,ht.zu]
    exact hj.zmC.le
  · have he:=hj.zhS hd (by positivity:0<η/4) hk
    linarith only [ht.fees,he,ha.missed]
  · have hg:=ziP (show Board d (bulk d (l i)) k t from ⟨ht.stream.all⟩)
      (2^l (i.val+1))
    have hh:=hl.trans (mul_le_of_le_one_left hw (show limit d H ε η≤1 from min_le_left ..))
    unfold amount
    linarith only [hg,ht.longs,hu,ha.nonneg,hw,
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (bulk d (l i)))]
end za.Group
end
noncomputable section
namespace za.Raw
open za.zf za.zw za.zd za.Prefix Finset Real
open scoped Classical
variable {m d j h:ℕ} {c:zb}
def zo (d:ℕ) (f:zb→ℝ) (p:zb × Ring3 m) :=
  f p.1*(pay d p.1*ze d p.1 p.2)
lemma zmb (x:ℤ) (w:Word) (hh:stopped d j h w) :
    flag d j h x w =
      ∑ v∈ frequencies j,(phase (v*(output w-(x:Ring3 (j+1))))).re:=by
  have he:=congrArg Complex.re (zgf d j h x w)
  simp only [Complex.ofReal_re,Complex.re_sum,za.zw.oscillation,if_pos hh] at he
  exact he
lemma zmc (x:ℤ) (w:Word) (hh : ¬stopped d j h w) :
    flag d j h x w=0:=by
  have he:=zgf d j h x w
  simpa only [za.zw.oscillation,if_neg hh,sum_const_zero,Complex.ofReal_eq_zero] using he
lemma znZ (x:ℤ) (z:Word→ℝ)
    (hz:∀ u v:Word,u.length=(h+1)*d→ v.length=(h+1)*d →
        zaf d ((h+1)*d) u v→ z u= z v)
    (hc:c∈ book d (h+1)) (hr:reached j h c) :
    |unitMass ((h+1)*d) c.sum * ∑ w∈ group d c,z w*flag d j h x w| ≤
      ∑ v∈ frequencies j,zo d (fun c => |z (zal d c)|) (c,v):=by
  let f:=fun (w:Word) (v:Ring3 (j+1)) => (phase (v*(output w-(x:Ring3 (j+1))))).re
  have he (w) (hw:w∈ group d c):z w*flag d j h x w =
      z (zal d c) * ∑ v∈ frequencies j,f w v:=by
    rw [zhI z hz hc hw,zmb x w ((zht hw).mpr hr)]
  rw [sum_congr rfl he,← mul_sum,sum_comm,← zX hc,abs_mul,
    abs_of_nonneg (show 0≤ unitMass (width d c) c.sum by unfold unitMass; have:=zy; positivity),abs_mul,
    mul_left_comm]
  simp only [zo,← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hu:0≤ unitMass (width d c) c.sum:=by unfold unitMass; have:=zy; positivity
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hu).trans ?_
  rw [mul_sum,mul_sum]
  exact sum_le_sum (fun v _ => zpt (zay hc) v (x:Ring3 (j+1)))
lemma zpX (d j h:ℕ) (x:ℤ) (z:Word→ℝ)
    (hz:∀ u v:Word,u.length=(h+1)*d→ v.length=(h+1)*d →
        zaf d ((h+1)*d) u v→ z u= z v) :
    |trial ((h+1)*d) (fun w => z w*flag d j h x w)| ≤
      ∑ p∈ sample d j h,zo d (fun c => |z (zal d c)|) p:=by
  rw [zgr,sample,sum_product,sum_filter]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine sum_le_sum fun c hc => ?_
  split
  next hr => exact znZ x z hz hc hr
  next hr =>
    have he (w) (hw:w∈ group d c):z w*flag d j h x w=0:=by
      rw [zmc x w (mt (zht hw).mp hr),mul_zero]
    rw [sum_eq_zero he,mul_zero,abs_zero]
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zf za.zd Finset Real
open scoped Classical
def Recover (d H:ℕ) (ε σ η:ℝ):Prop :=
  ∃ M K:ℝ,0≤ M∧∀ m,∃ P:Class m,Bound d power P M ∧
    ∀ v s e w,zs (m:=m) d v s e w →
      view d H ε (flat s++e)<σ*total d s e →
      ∃ z,P (flat s++e) v z∧ z≤ K+η*total d s e
def Recovery (d:ℕ) (ε:ℝ):Prop :=
  ∀ η:ℝ,0<η→∃ H₀:ℕ,∃ σ:ℝ,0<σ∧∀ H,H₀≤ H→ Recover d H ε σ η
variable {d H j h m k:ℕ} {ε σ M K g x:ℝ} {P:Class m} {c:zb}
  {v w:Ring3 m} {s:Trail m} {e:zb}
def warrant (d:ℕ) (P:Class m) (x:ℝ) (c:zb) (v:Ring3 m):Prop :=
  ∃ z,P c v z∧ pay d c*ze d c v≤ cost d power c v z*exp (-x)
lemma zrI (hp:∃ z,P c v z∧ z ≤ -x):warrant d P x c v:=by
  obtain ⟨z,hz,he⟩:=hp
  have hf:=zU d c v
  have hq:pay d c*ze d c v≤ pay d c*ze d c v^power:=by
    simpa [cost] using zcc d c v zaI.le zcE.le (z:=0) le_rfl
  refine ⟨z,hz,?_⟩
  rw [cost,mul_assoc,← exp_add]
  exact hq.trans
    (le_mul_of_one_le_right
      (mul_nonneg (zp ..) (rpow_nonneg hf.1 _))
      (one_le_exp_iff.mpr (by linarith only [he])))
lemma zrJ (hp:∃ z,P c v z∧ z≤ K-x)
    (hf:ze d c v≤ ze d c v^power*exp (-K)) :
    warrant d P x c v:=by
  obtain ⟨z,hz,he⟩:=hp
  refine ⟨z,hz,?_⟩
  rw [cost,mul_assoc,← exp_add]
  refine (mul_le_mul_of_nonneg_left hf (zp ..)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [he]))
    (mul_nonneg (zp ..) (rpow_nonneg (zU ..).1 _))
def twoCases (d k:ℕ) (K:ℝ) (P:Class m):Class m:=fun c v z =>
  shift (-fixedCost d) (scarce m d k) c v z∨ shift (-K) P c v z
def netPrice (d:ℕ) (M K:ℝ) :=
  2*(2:ℝ)^d*exp (-(-fixedCost d))+M*exp (-(-K))
lemma zrz (hd:zI d k) (hp:Bound d power P M) :
    Bound d power (twoCases d k K P) (netPrice d M K):=by
  have hs:Bound d power (shift (-fixedCost d) (scarce m d k))
      (2*(2:ℝ)^d*exp (-(-fixedCost d))) :=
    (zqb hd m).zaY le_rfl zaI.le (fun _ _ _ ⟨y,hy,hz⟩ => ⟨y,hy,hz.ge⟩)
  exact hs.union (hp.shifted zaI.le (-K)) (fun _ _ _ h => h)
def margin (d:ℕ) (g:ℝ):=min (zz/2) (za.Raw.rebate d g/2)
lemma zgT (hd:0< d) (hg:0< g):0< margin d g :=
  lt_min (div_pos zep (by norm_num)) (div_pos (zhu hd hg) (by norm_num))
lemma zs.warrant (hd:zI d k) (hg:0< g) (hp:zax d g)
    (h:zs d v s e w) (hx:x≤ margin d g*total d s e)
    (hs:∃ z,P (flat s++e) v z∧ z≤ K+za.Raw.rebate d g/2*total d s e) :
    za.Raw.warrant d (twoCases d k K P) x (flat s++e) v:=by
  rcases le_total (mass (point d k) s) (fraction d*total d s e) with hh|hh
  · obtain ⟨y,hy,he⟩:=h.scarce hd hh
    have h₁:=hx.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (zbq ..))
    exact zrI ⟨y+(-fixedCost d),Or.inl ⟨y,hy,rfl⟩,by linarith only [he,h₁]⟩
  obtain ⟨y,hy,he⟩:=hs
  have h₂:=hx.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (zbq ..))
  exact zrJ (K:=za.Raw.rebate d g*total d s e)
    ⟨y+(-K),Or.inr ⟨y,hy,rfl⟩,by linarith only [he,h₂]⟩
      (by rw [← neg_mul]; exact h.rebate hg hp hh)
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zf za.zd Finset Real
open scoped Classical
variable {d H j h m k:ℕ} {ε σ M K g x:ℝ} {P:Class m} {c:zb}
  {v w:Ring3 m} {s:Trail m} {e:zb}
def rateIndex (d:ℕ) (g:ℝ):=margin d g/zW d
lemma zph (hd:0< d) (hg:0< g):0< rateIndex d g :=
  div_pos (zgT hd hg) (zca d)
def certified (d H:ℕ) (ε σ:ℝ) (c:zb) (v:Ring3 m) (n:ℕ):Prop :=
  σ*n≤ view d H ε c∧∃ s e w,zs d v s e w∧ total d s e≤ n
lemma zmh (d j h:ℕ):sizeLog d (j-1) h^2≤ sizeLog d j h^2:=by
  unfold sizeLog
  have hx: (((j-1+2:ℕ)):ℝ)≤((j+2:ℕ):ℝ):=by
    exact_mod_cast (show j-1+2≤ j+2 by omega)
  apply pow_le_pow_left₀
  · exact log_nonneg (by
      linarith only [Nat.cast_nonneg (α:=ℝ) (j-1+2),Nat.cast_nonneg (α:=ℝ) ((h+1)*d)])
  exact log_le_log (by positivity) (add_le_add (add_le_add le_rfl hx) le_rfl)
lemma zpY {v:Ring3 (j+1)} (hp: (c,v)∈ sample d j h) :
    sizeLog d j h^2≤ lengthLog d c^2:=by
  obtain ⟨hc,hr,_⟩:=zcM.mp hp
  unfold sizeLog lengthLog
  rw [zX hc]
  apply pow_le_pow_left₀
  · exact log_nonneg (by
      linarith only [Nat.cast_nonneg (α:=ℝ) (j+2),Nat.cast_nonneg (α:=ℝ) ((h+1)*d)])
  have hh: (((j+2:ℕ)):ℝ)≤ c.sum+2:=by
    exact_mod_cast (show j+2≤ c.sum+2 from Nat.add_le_add_right hr.2.le 2)
  exact log_le_log (by positivity) (by linarith only [hh])
lemma zpW (hd:zI d k) (hg:0< g) (hp:zax d g)
    (hs:0<σ) {P:Class (j+1)}
    (hb:∀ v s e w,zs d v s e w →
      view d H ε (flat s++e)<σ*total d s e →
      ∃ z,P (flat s++e) v z∧ z≤ K+rebate d g/2*total d s e)
    {v:Ring3 (j+1)} (ha: (c,v)∈ sample d j h)
    (hn : ¬warrant d (twoCases d k K P) (rateIndex d g*sizeLog d j h^2) c v) :
    ∃ n:ℕ,sizeLog d (j-1) h^2≤ zW d*n∧ certified d H ε (σ/2) c v n:=by
  obtain ⟨s,e,w,rfl,hh⟩:=zmv (zhC ha)
  have he:=(zpY ha).trans (hh.length hd.pos)
  have hu:rateIndex d g*sizeLog d j h^2≤ margin d g*total d s e:=by
    rw [rateIndex,div_mul_eq_mul_div,div_le_iff₀ (zca _)]
    exact (mul_le_mul_of_nonneg_left he (zgT hd.pos hg).le).trans_eq (by ring)
  have hv:σ*total d s e≤ view d H ε (flat s++e) :=
    le_of_not_gt fun ht => hn (hh.warrant hd hg hp hu (hb v s e w hh ht))
  let n :=⌈total d s e⌉₊
  have hl:total d s e≤ n:=Nat.le_ceil _
  have ht: (n:ℝ)≤2*total d s e:=by
    have hj: (n:ℝ)< total d s e+1:=Nat.ceil_lt_add_one (zbq ..)
    linarith only [hj,hh.positive hd.pos]
  exact ⟨n,((zmh d j h).trans he).trans
    (mul_le_mul_of_nonneg_left hl (zca _).le),
    le_trans (by linarith only [mul_le_mul_of_nonneg_left ht hs.le]) hv,s,e,w,hh,hl⟩
lemma zon (hP:Bound d power P M)
    (S:Finset (zb × Ring3 m)) (f:zb→ℝ)
    (hf:∀ p∈ S,f p.1≤1)
    (hs:∀ p∈ S,post d p.1 p.2=0∧ warrant d P x p.1 p.2) :
    ∑ p∈ S,zo d f p≤ M*exp (-x):=by
  choose! z hz using fun p hh => (hs p hh).2
  have he:=hP.test S Prod.fst Prod.snd z 0
    (fun _ _ _ _ h => h) (fun p hh => (hs p hh).1) (fun p hh => (hz p hh).1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  rw [sum_mul]
  exact sum_le_sum fun p hh =>
    (mul_le_of_le_one_left (mul_nonneg (zp ..) (zU ..).1)
      (hf p hh)).trans (hz p hh).2
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zf za.zd Finset Real
open scoped Classical
variable {d H j h m n:ℕ} {ε σ M x:ℝ}
def reward (d H n:ℕ) (ε σ:ℝ) (f:zb→ℝ) (c:zb) :=
  pay d c*(f c*mark (σ*n≤ view d H ε c))
lemma zji (hd:0< d) (S:Finset (zb × Ring3 m)) (c:zb)
    (f:zb→ℝ) (hf:0≤ f c)
    (hs:∀ p∈ S,certified d H ε σ p.1 p.2 n) :
    ∑ p∈ S with p.1= c,zo d f p ≤
      exp (zR d*n)*reward d H n ε σ f c:=by
  let T:=S.filter (fun p => p.1= c)
  have hi:Set.InjOn (fun p:zb × Ring3 m => p.2) ↑T:=by
    intro p hp q hq he
    obtain ⟨_,h₁⟩:=mem_filter.mp (show p∈ T from hp)
    obtain ⟨_,h₂⟩:=mem_filter.mp (show q∈ T from hq)
    exact Prod.ext (h₁.trans h₂.symm) he
  have ht: (T.card:ℝ)≤ exp (zR d*n):=by
    rw [← card_image_of_injOn hi]
    apply zlC hd
    intro v hv
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hv
    exact (hs p (mem_filter.mp hp).1).2
  have he (p) (hp:p∈ T):zo d f p≤ reward d H n ε σ f c:=by
    obtain ⟨hh,hu⟩:=mem_filter.mp hp
    rw [← hu,zo,reward,mark,if_pos (hs _ hh).1,mul_one,mul_comm (pay d p.1) (f p.1)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (zp ..) (zU ..).2) (by rw [hu]; exact hf)
  refine (sum_le_sum he).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ht
    (mul_nonneg (zp ..) (mul_nonneg hf (znk _)))
lemma zjk (hd:0< d) (S:Finset (zb × Ring3 m)) (f:zb→ℝ)
    (hf:∀ c,0≤ f c) (hS:∀ p∈ S,p.1∈ book d h)
    (hs:∀ p∈ S,certified d H ε σ p.1 p.2 n) :
    ∑ p∈ S,zo d f p≤ exp (zR d*n) *
      ∑ c∈ book d h,reward d H n ε σ f c:=by
  rw [← sum_fiberwise_of_maps_to (g:=Prod.fst) hS,mul_sum]
  exact sum_le_sum fun c _ => zji hd S c f (hf c) hs
lemma zjj {P:Class (j+1)} (hd:0< d) (hP:Bound d power P M)
    (f:zb→ℝ) (hf:∀ c,0≤ f c) (hn:∀ c∈ book d (h+1),f c≤1)
    (hs:∀ p∈ sample d j h,¬warrant d P x p.1 p.2 →
      ∃ n:ℕ,sizeLog d (j-1) h^2≤ zW d*n∧ certified d H ε σ p.1 p.2 n) :
    ∃ bins:Finset ℕ,(∀ n∈ bins,sizeLog d (j-1) h^2≤ zW d*n) ∧
      ∑ p∈ sample d j h,zo d f p≤ M*exp (-x) +
        ∑ n∈ bins,exp (zR d*n) * ∑ c∈ book d (h+1),reward d H n ε σ f c:=by
  let payNow:=fun p:zb × Ring3 (j+1) => warrant d P x p.1 p.2
  let T:=(sample d j h).filter (fun p => ¬payNow p)
  have hm (p) (hp:p∈ T):=hs p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  choose! u hu using hm
  refine ⟨T.image u,?_,?_⟩
  · intro n hn
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hn
    exact (hu p hp).1
  rw [← sum_filter_add_sum_filter_not (sample d j h) payNow]
  apply add_le_add
  · exact zon hP _ _ (fun p hp => hn _ (zcM.mp (mem_filter.mp hp).1).1)
      (fun p hp => ⟨(zhC (mem_filter.mp hp).1).endAt,(mem_filter.mp hp).2⟩)
  · rw [← sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem u hp)]
    refine sum_le_sum fun n _ => zjk hd _ f hf ?_ ?_
    · intro p hp
      exact (zcM.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    · intro p hp
      obtain ⟨hp',rfl⟩:=mem_filter.mp hp
      exact (hu p hp').2
end za.Raw
end
noncomputable section
namespace za.Raw
open za.zf za.zd Finset Real
open scoped Classical
variable {d k:ℕ} {ε σ:ℝ}
def zcZ:ℝ:=1/640000
lemma ziC:0< zcZ:=by norm_num [zcZ]
end za.Raw
end
noncomputable section
namespace za.Group
open za.Raw za.Scan za.Full Finset Real
open za.zd (Ring3)
open scoped Classical
variable {d H k₀ k m N:ℕ} {ε η A:ℝ} {l:ℕ→ℕ} {J K:ℕ→ℝ}
  {s:Trail m} {v w:Ring3 m} {e:zb}
def zfo (m d H k N:ℕ) (l:ℕ→ℕ) (J:ℕ→ℝ):Class m :=
  fun c v z => ∃ i:Fin N,stage m d H (bulk d (l i)) k (J i) c v z
def menuPrice (d N:ℕ) (K:ℕ→ℝ) :=∑ i:Fin N,K i*2*2^d
lemma zjR (hd:1024≤ d)
    (hm:Menu d k ε η (limit d H ε η) N l J K) (m:ℕ) :
    Bound d power (zfo m d H k N l J) (menuPrice d N K):=by
  have hp (i:Fin N):=(hm.options i).bound hd m H
  have hn (i:Fin N):0≤ K i*2*2^d:=(hp i).nonneg
  refine Bound.byPieces (sum_nonneg (fun i _ => hn i)) hp ?_ (fun _ _ _ h => h)
  exact fun S => sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => hn i)
lemma zjS (hd:0< d) (hε:0<ε) (hη:0<η)
    (hk:48*33280/(2:ℝ)^k≤η/4/2)
    (hm:Menu d k ε η (limit d H ε η) N l J K)
    (ha:Pad d η (limit d H ε η) (l N) A)
    (hj:zs d v s e w)
    (hl:view d H ε (flat s++e)< zi d η/2*total d s e) :
    ∃ z,zfo m d H k N l J (flat s++e) v z∧ z≤η*A+η*total d s e:=by
  obtain ⟨i,t,he,ht⟩:=prepared hd hε hη hk hm ha hj
  have hu:view d H ε (zm t++e)< zi d η/2*(total d s e+A):=by
    rw [he]
    exact hl.trans_le (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha.nonneg)
      (div_nonneg (zcQ _ hη).le (by norm_num)))
  obtain ⟨z,hz,hp⟩:=(hm.options i).recover hη ht hu
  rw [← he]
  exact ⟨z,⟨i,hz⟩,hp.trans_eq (by ring)⟩
lemma zpw (hd:zI d k₀) (hε:0<ε):Recovery d ε:=by
  intro η hη
  refine ⟨1,zi d η/2,div_pos (zcQ _ hη) (by norm_num),?_⟩
  intro H _
  obtain ⟨k,h₀,hk⟩:=zjD k₀ hη
  obtain ⟨N,l,J,K,hm⟩:=znt hd h₀ hε hη (zdI d H hε hη)
  obtain ⟨A,ha⟩:=zof d (l N) hη (zdI d H hε hη)
  have hp:=zjR hd.tiny.wide hm
  refine ⟨_,η*A,(hp 0).nonneg,?_⟩
  intro m
  exact ⟨_,hp m,fun _ _ _ _ hj hl => zjS hd.pos hε hη hk hm ha hj hl⟩
end za.Group
end
noncomputable section
namespace zbs.Marked
open za.zf za.Raw za.zd Finset Real zc.Cover
open scoped Classical
def BinEstimate (d H:ℕ) (ε σ F C B r:ℝ):Prop :=
  ∀ j h:ℕ,∀ x:ℤ,∀ z:Word→ℝ,
    (∀ w:Word,w.length=(h+1)*d → |z w| ≤ 1) →
    (∀ u v:Word,u.length=(h+1)*d→ v.length=(h+1)*d →
      zaf d ((h+1)*d) u v→ z u= z v) →
    ∃ bins:Finset ℕ,(∀ m∈ bins,(sizeLog d (j-1) h)^2≤ C*m) ∧
      |trial ((h+1)*d) (fun w => z w*flag d j h x w)| ≤
        B*za.zf.decay d r (j,h) + ∑ m∈ bins,exp (F*m)*trial ((h+1)*d)
          (fun w => |z w| * mark (σ*m≤ cover d H ((h+1)*d) ε w))
lemma zpa {d k:ℕ} (hd:zI d k) :
    ∃ H₀:ℕ,∃ σ r:ℝ,0<σ∧0< r∧∀ H≥ H₀,∃ B:ℝ,0≤ B ∧
      BinEstimate d H zcZ σ (zR d) (zW d) B r:=by
  obtain ⟨g,hg,hp⟩:=zov hd.pos
  obtain ⟨H₀,σ,hs,hH⟩:=za.Group.zpw hd ziC
    (rebate d g/2) (div_pos (zhu hd.pos hg) (by norm_num))
  refine ⟨H₀,σ/2,rateIndex d g,by positivity,zph hd.pos hg,?_⟩
  intro H h₀
  obtain ⟨M,K,hM,hB⟩:=hH H h₀
  refine ⟨netPrice d M K,by unfold netPrice; positivity,?_⟩
  intro j h x z hz hv
  obtain ⟨P,hP,hh⟩:=hB (j+1)
  let f:=fun c => |z (zal d c)|
  have hf (c) (hc:c∈ book d (h+1)):f c≤1 :=
    hz _ ((zV (zbK (zay hc))).1.trans (zX hc))
  obtain ⟨bins,hb,he⟩:=zjj hd.pos (zrz (K:=K) hd hP)
    f (fun _ => abs_nonneg _) hf (fun p ha => zpW hd hg hp hs hh ha)
  refine ⟨bins,hb,(zpX d j h x z hv).trans ?_⟩
  simp_rw [zrF _ _ _ _ _ _ hv]
  unfold za.zf.decay
  rw [neg_mul]
  exact he
end zbs.Marked
end
noncomputable section
namespace zbs.Marked
open za.zf za.Raw Finset Real zc.Cover
open scoped Classical
lemma zjm:zI (2^60) 48 :=
  zqo 48 60 (by norm_num) (by norm_num) (by norm_num)
    zkQ (by norm_num [zz])
end zbs.Marked
end
open za.zf zc.Cover

theorem OMA.solution : OMA.R_oeis_a176014_R1_H2_R2.H1 := by
  intro a b p a0 b0 a1 b1 p0 p1 u v g u0 u1 v0 v1 g0 g1 d hd
  have ea:a= ones:=by
    funext w
    induction w with
    | nil => exact a0
    | cons i w ih => rw [a1,ih]; cases i <;> rfl
  have eb:b= zac:=by
    funext w
    induction w with
    | nil => exact b0
    | cons i w ih => rw [b1,ih]; cases i <;> rfl
  have ep:p= trial:=by
    funext n f
    induction n generalizing f with
    | zero => exact p0 f
    | succ n ih => rw [p1,ih,ih]; rfl
  have eu:u= zc.Cover.zt:=by
    funext t
    induction t with
    | nil => exact u0
    | cons e t ih => cases e; rw [u1,ih]; rfl
  have ev:v= price logSegment logGap:=by
    funext i t
    induction t generalizing i with
    | nil => exact v0 i
    | cons e t ih => cases e; rw [v1,ih]; rfl
  have eg:g= Legal:=by
    funext o H i k t
    induction t generalizing i with
    | nil => exact g0 o H i k
    | cons e t ih => cases e; rw [g1,ih]; rfl
  subst a b p u v g
  have h:za.Raw.zI d 48:=hd.symm ▸ zbs.Marked.zjm
  exact zbs.Marked.zpa h
