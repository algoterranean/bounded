import CleanSyntax3489
namespace ATG.PAResearch.A3489
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380 ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3481
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
variable(D:CleanData3489 A P)

-- Free [L,q,b,n,T,start,s,h,mx,K,U,r,a,B,out,W,base].
noncomputable def cleanEnv3489(L start s base:A.α):A.Env:=fun j=>match j with
 |0=>L|1=>cq3489 A P D|2=>cb3489 A P D|3=>D.n|4=>D.T|5=>start|6=>s|7=>D.h
 |8=>D.mx|9=>D.K|10=>D.U|11=>D.r|12=>D.a|13=>D.B|14=>D.out|15=>D.W|_=>base
def findMap3489:TS:=fun j=>match j with
 |0=>.var 2|1=>.var 3|2=>.var 4|3=>.var 5|4=>.add (.var 6) (.var 0)
 |5=>.var 7|6=>.succ (.var 4)|7=>.succ (.var 0)|8=>.var 8
 |9=>.var 9|10=>.var 10|11=>.var 11|12=>.var 12|13=>.var 13|14=>.var 14
 |15=>.var 15|16=>.var 16|17=>.var 17|_=>.var 5
def findD3489:DFormula:=.imp (dle (.var 0) (.var 1)) (substF findMap3489 cleanFrameD3489)
def wipeMap3489:TS:=fun j=>match j with
 |0=>.var 3|1=>.var 4|2=>.var 5|3=>.var 6|4=>.add (.var 7) (.var 1)
 |5=>.var 8|6=>.succ (.var 5)|7=>.var 0|8=>.var 9
 |9=>.var 10|10=>.var 11|11=>.var 12|12=>.var 13|13=>.var 14|14=>.var 15
 |15=>.var 16|16=>.var 17|17=>.var 18|_=>.var 0
def wipeD3489:DFormula:=.imp (dle (.var 0) (.var 1))
 (.ex (dand (.eq (.add (.var 1) (.var 0)) (.var 2)) (substF wipeMap3489 cleanFrameD3489)))
def OldScratch3489(base:A.α):Prop:=
 ∀x,leP A x D.T→pairAtI M D.W (sCellAt M (cq3489 A P D) (cb3489 A P D) D.n D.T base A.zero x) (D.V x)
include P in
theorem findExact3489(i L start base:A.α)(hb:OldScratch3489 A P D base):
 feval E (Arithmetic.push i (cleanEnv3489 A P D L start (cleanState3489 A P D.q0 0 D.side.val D.sg) base)) findD3489↔
 (leP A i L→FindFrame3489 A P D (A.add start i) (A.succ i)):=by
 unfold findD3489
 rw [Arithmetic.feval,Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 rw [Arithmetic.substF_eval,cleanDirectExact3489 A P _ D.V,cleanDirectFrame3489 A P]
 · simp only [findMap3489,Arithmetic.envT,Arithmetic.teval,cleanEnv3489]
   unfold FindFrame3489 CleanFrame3489 fv3489
   apply and_congr _ Iff.rfl
   unfold SFrame
   apply and_congr Iff.rfl
   apply and_congr Iff.rfl
   apply forall_congr';intro j
   apply imp_congr Iff.rfl
   apply and_congr Iff.rfl
   apply and_congr Iff.rfl
   apply forall_congr';intro x
   apply imp_congr_ctx Iff.rfl;intro hx
   unfold wipeV3489 fullV3489
   by_cases hj:j=A.zero <;> simp [hj,hx] <;> rfl
 · simpa only [findMap3489,Arithmetic.envT,Arithmetic.teval,cleanEnv3489] using hb
include P in
theorem wipeExact3489(i L start base:A.α)(hb:OldScratch3489 A P D base):
 feval E (Arithmetic.push i (cleanEnv3489 A P D L start (cleanState3489 A P D.q0 1 D.side.val D.sg) base)) wipeD3489↔
 (leP A i L→∃p,A.add i p=L∧WipeFrame3489 A P D (A.add start i) p):=by
 unfold wipeD3489
 rw [Arithmetic.feval,Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 apply exists_congr;intro p
 rw [Arithmetic.dand_eval,Arithmetic.substF_eval,cleanDirectExact3489 A P _ D.V,cleanDirectFrame3489 A P]
 · simp only [wipeMap3489,Arithmetic.envT,Arithmetic.teval,cleanEnv3489,Arithmetic.feval]
   rfl
 · simpa only [wipeMap3489,Arithmetic.envT,Arithmetic.teval,cleanEnv3489] using hb

include P in
theorem findAll3489(L start base:A.α)(hb:OldScratch3489 A P D base)
 (hEnd:leP A (A.add start L) D.T)(hf:FindFrame3489 A P D start (A.succ A.zero))
 (hbin:∀p,ltP A A.zero p→ltP A p (A.succ L)→D.V p=A.zero∨D.V p=num M 1):
 FindFrame3489 A P D (A.add start L) (A.succ L):=by
 let η:=cleanEnv3489 A P D L start (cleanState3489 A P D.q0 0 D.side.val D.sg) base
 have h0:feval E (Arithmetic.push A.zero η) findD3489:=
   (findExact3489 A P D _ _ _ _ hb).mpr (fun _=>by rw [(C).add0];exact hf)
 have hs(i:A.α)(hprev:feval E (Arithmetic.push i η) findD3489):
   feval E (Arithmetic.push (A.succ i) η) findD3489:=by
   apply (findExact3489 A P D _ _ _ _ hb).mpr;intro hi
   have hlt:ltP A i L:=(succ_le_lt A C _ _).mp hi
   have ht:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have hcur:ltP A (A.succ i) (A.succ L):=(lt_succ_le A C _ _).mpr hi
   have hframe:=(findExact3489 A P D _ _ _ _ hb).mp hprev (lt_le A _ _ hlt)
   have hh:=findAdvance3489 A P D (A.add start i) (A.succ i) ht hframe (hbin _ (succ_pos A C _) hcur)
   rw [(C).addS];exact hh
 exact (findExact3489 A P D _ _ _ _ hb).mp (expanded_induction A C findD3489 η h0 hs L) (le_refl A C _)

include P in
theorem wipeAll3489(L start base:A.α)(hb:OldScratch3489 A P D base)
 (hEnd:leP A (A.add start L) D.T)(hf:WipeFrame3489 A P D start L)
 (hbin:∀p,ltP A A.zero p→ltP A p (A.succ L)→D.V p=A.zero∨D.V p=num M 1):
 WipeFrame3489 A P D (A.add start L) A.zero:=by
 let η:=cleanEnv3489 A P D L start (cleanState3489 A P D.q0 1 D.side.val D.sg) base
 have h0:feval E (Arithmetic.push A.zero η) wipeD3489:=
   (wipeExact3489 A P D _ _ _ _ hb).mpr (fun _=>⟨L,zero_add A C _,by rw [(C).add0];exact hf⟩)
 have hs(i:A.α)(hprev:feval E (Arithmetic.push i η) wipeD3489):
   feval E (Arithmetic.push (A.succ i) η) wipeD3489:=by
   apply (wipeExact3489 A P D _ _ _ _ hb).mpr;intro hi
   have hlt:ltP A i L:=(succ_le_lt A C _ _).mp hi
   have ht:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   obtain ⟨old,hold,hframe⟩:=(wipeExact3489 A P D _ _ _ _ hb).mp hprev (lt_le A _ _ hlt)
   obtain ⟨p,hp⟩:=hlt
   have he:old=A.succ p:=add_cancel_left A C _ _ i (hold.trans hp.symm)
   subst old
   have hpL:leP A (A.succ p) L:=by rw [←hold];exact add_ge_right A C _ _
   have hbin':=hbin _ (succ_pos A C _) ((lt_succ_le A C _ _).mpr hpL)
   have hh:=wipeAdvance3489 A P D (A.add start i) p ht hframe hbin'
   rw [←(C).addS] at hh
   refine ⟨p,?_,hh⟩
   rw [succ_add A C,←(C).addS];exact hold
 obtain ⟨old,hold,hframe⟩:=(wipeExact3489 A P D _ _ _ _ hb).mp (expanded_induction A C wipeD3489 η h0 hs L) (le_refl A C _)
 have he:old=A.zero:=add_cancel_left A C _ _ _ (hold.trans ((C).add0 _).symm)
 subst old;exact hframe

#print axioms findExact3489
#print axioms wipeExact3489
#print axioms findAll3489
#print axioms wipeAll3489
end ATG.PAResearch.A3489
