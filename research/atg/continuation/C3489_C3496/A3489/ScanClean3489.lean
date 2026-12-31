import CleanStep3489
namespace ATG.PAResearch.A3489
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380 ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3463
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

open ATG.PAResearch.A3481


-- Use the original packed query, never re-encode it. Initial grid
-- values are supplied by a genuine source-terminal frame.
structure CleanData3489 where
 q0:A.α
 b0:A.α
 E0:A.α
 R0:A.α
 n:A.α
 T:A.α
 e:A.α
 W:A.α
 F:A.α
 mx:A.α
 K:A.α
 U:A.α
 r:A.α
 a:A.α
 B:A.α
 out:A.α
 h:A.α
 v:Nat
 side:Fin 3
 sg:Nat
 V:A.α→A.α
 ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F
 ho:leP A out T
 hv:v<3
 hsg:sg<2
 hread:ClearV A P mx K U r a B (num M 1) h=num M v
variable(D:CleanData3489 A P)
noncomputable def cq3489:=wrapQ A P D.q0
noncomputable def cb3489:=(M).length (A.succ (cq3489 A P D))
noncomputable def fv3489:=fullV3489 A P D.V D.mx D.K D.U D.r D.a D.B
noncomputable def wv3489(p:A.α):=wipeV3489 A P D.V p D.mx D.K D.U D.r D.a D.B
def FindFrame3489(i p:A.α):Prop:=
 CleanFrame3489 A P (cq3489 A P D) (cb3489 A P D) D.n D.T i (cleanState3489 A P D.q0 0 D.side.val D.sg)
 p D.h A.zero A.zero A.zero A.zero A.zero A.zero D.out D.W (fv3489 A P D)
def WipeFrame3489(i p:A.α):Prop:=
 CleanFrame3489 A P (cq3489 A P D) (cb3489 A P D) D.n D.T i (cleanState3489 A P D.q0 1 D.side.val D.sg)
 p D.h A.zero A.zero A.zero A.zero A.zero A.zero D.out D.W (wv3489 A P D p)

include P in
theorem findAdvance3489(i p:A.α)(ht:ltP A i D.T)(hf:FindFrame3489 A P D i p)
 (hbin:D.V p=A.zero∨D.V p=num M 1):
 FindFrame3489 A P D (A.succ i) (A.succ p):=by
 have run (w:Nat)(hw:w<2)(hval:D.V p=num M w):=cleanStep3489 A P D.q0 D.b0 D.E0 D.R0 D.n D.T i D.e D.W D.F D.out p (A.succ p) D.h 0 D.side D.sg w D.v
   (fv3489 A P D) (fv3489 A P D) D.ctx ht D.ho D.hsg (by omega) D.hv (Or.inl rfl)
   hf (by simpa [fv3489,fullV3489] using hval) (by simpa [fv3489,fullV3489,nOneNe A P] using D.hread)
   (Or.inl ⟨rfl,by omega,rfl⟩)
   (by intro x hx;constructor;· intro he;subst x;simpa [fv3489,fullV3489,show w≠2 by omega] using hval
       · intro _;rfl)
   (fun _=>rfl)
 rcases hbin with hz|h1
 · exact run 0 (by decide) hz
 · exact run 1 (by decide) h1

include P in
theorem wipeAdvance3489(i p:A.α)(ht:ltP A i D.T)(hf:WipeFrame3489 A P D i (A.succ p))
 (hbin:D.V (A.succ p)=A.zero∨D.V (A.succ p)=num M 1):
 WipeFrame3489 A P D (A.succ i) p:=by
 have hcut:∀x,x≠A.succ p→(leP A x (A.succ p)↔leP A x p):=by
   intro x hn;constructor
   · intro hx
     rcases (L2525.le_lt_or_eq A C x (A.succ p)).mp hx with hl|he
     · exact (lt_succ_le A C _ _).mp hl
     · exact False.elim (hn he)
   · intro hx;exact le_trans A C _ _ _ hx (lt_le A _ _ (lt_self_succ A C _))
 have hnew:∀x,leP A x D.T→(x=A.succ p→wv3489 A P D p A.zero x=A.zero)∧
     (x≠A.succ p→wv3489 A P D p A.zero x=wv3489 A P D (A.succ p) A.zero x):=by
   intro x hx;constructor
   · intro he;subst x
     simp [wv3489,wipeV3489,lt_not_le A C _ _ (lt_self_succ A C p)]
   · intro hn
     simp only [wv3489,wipeV3489,if_pos rfl]
     rw [hcut x hn]
 have run (w:Nat)(hw:w<2)(hval:D.V (A.succ p)=num M w):=cleanStep3489 A P D.q0 D.b0 D.E0 D.R0 D.n D.T i D.e D.W D.F D.out (A.succ p) p D.h 1 D.side D.sg w D.v
   (wv3489 A P D (A.succ p)) (wv3489 A P D p) D.ctx ht D.ho D.hsg (by omega) D.hv (Or.inr (by omega))
   hf (by simpa [wv3489,wipeV3489,le_refl A C] using hval) (by simpa [wv3489,wipeV3489,nOneNe A P] using D.hread)
   (Or.inr ⟨Or.inl (by decide),rfl⟩)
   (by simpa using hnew)
   (by intro x;simp [wv3489,wipeV3489,nOneNe A P])
 rcases hbin with hz|h1
 · exact run 0 (by decide) hz
 · exact run 1 (by decide) h1

include P in
theorem turnWipe3489(i p:A.α)(ht:ltP A i D.T)(hf:FindFrame3489 A P D i (A.succ p))
 (hmarker:D.V (A.succ p)=num M 2)(hblank:∀x,ltP A (A.succ p) x→D.V x=A.zero):
 WipeFrame3489 A P D (A.succ i) p:=by
 apply cleanStep3489 A P D.q0 D.b0 D.E0 D.R0 D.n D.T i D.e D.W D.F D.out (A.succ p) p D.h 0 D.side D.sg 2 D.v
   (fv3489 A P D) (wv3489 A P D p) D.ctx ht D.ho D.hsg (by decide) D.hv (Or.inl rfl) hf
 · simpa [fv3489,fullV3489] using hmarker
 · simpa [fv3489,fullV3489,nOneNe A P] using D.hread
 · exact Or.inr ⟨Or.inr rfl,rfl⟩
 · intro x hx;constructor
   · intro he;subst x;simp [wv3489,wipeV3489,lt_not_le A C _ _ (lt_self_succ A C p)]
   · intro hn
     simp only [wv3489,wipeV3489,fv3489,fullV3489,if_pos rfl]
     by_cases hl:leP A x p
     · simp [hl]
     · have hh:ltP A (A.succ p) x:=by
         rcases trichotomy A C x (A.succ p) with h|h|h
         · exact False.elim (hl ((lt_succ_le A C _ _).mp h))
         · exact False.elim (hn h)
         · exact h
       simp [hl,hblank _ hh]
 · intro x;simp [wv3489,wipeV3489,fv3489,fullV3489,nOneNe A P]

include P in
theorem wipeOrigin3489(i:A.α)(hf:WipeFrame3489 A P D i A.zero)(hleft:D.V A.zero=num M 2):
 OriginFrame3481 A P (cq3489 A P D) (cb3489 A P D) D.n D.T i
 (originState3481 A P D.q0 D.side.val D.sg) D.h D.mx D.K D.U D.r D.a D.B D.out D.W:=by
 have he:wv3489 A P D A.zero=OriginV3481 A P D.mx D.K D.U D.r D.a D.B:=by
   funext j x;by_cases hj:j=A.zero
   · subst j
     by_cases hx:x=A.zero
     · subst x;simp [wv3489,wipeV3489,OriginV3481,le_refl A C,hleft]
     · have hn:¬leP A x A.zero:=by intro h;exact hx (le_antisymm A C _ _ h (zero_le A C _))
       simp [wv3489,wipeV3489,OriginV3481,hx,hn]
   · simp [wv3489,wipeV3489,OriginV3481,hj]
 unfold WipeFrame3489 CleanFrame3489 at hf
 rw [he] at hf
 exact hf
#print axioms findAdvance3489
#print axioms wipeAdvance3489
#print axioms turnWipe3489
#print axioms wipeOrigin3489
end ATG.PAResearch.A3489
