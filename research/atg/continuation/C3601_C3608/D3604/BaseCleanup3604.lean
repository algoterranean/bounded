import BaseErase3604
namespace ATG.PAResearch.D3604
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.D3548 ATG.PAResearch.D3556
open ATG.PAResearch.D3564 ATG.PAResearch.D3572 ATG.PAResearch.D3580 ATG.PAResearch.D3588 ATG.PAResearch.D3596
open ATG.PAResearch.L3386 ATG.PAResearch.L3346 ATG.PAResearch.L3245 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L3338 ATG.PAResearch.L3330
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000


def blankBackCoreD3604:DFormula:=dand
 (bitD (.var 7) (stateT3346 (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 6) (.var 0)) (.var 8)))
 (dand backHeadD3548 (dand
  (twoBitsD3346 (.var 7) (baseEraseCellT3604 0 .zero))
  (.all (.imp (dlt .zero (.var 0))
    (.imp (dle (.var 0) (.var 6)) (zeroBitsD3548 (.var 8) (baseEraseCellT3604 1 (.var 0))))))))
def blankBackD3604:DFormula:=.imp (dle (.var 0) (.var 1)) blankBackCoreD3604
def BlankBackCore3604(k m q b n T start W S:A.α):Prop:=
 let row:=A.add start k
 (M).bit (stateAtI M q b n T row S) W∧
 (∃p,A.add p k=m∧(M).bit (headAtI M q b n T row (num M 1) p) W)∧
 twoBits3346 A P W (cellAtI M q b n T row (num M 1) A.zero)∧
 (∀p,ltP A A.zero p→leP A p T→zeroBits3548 A P W (cellAtI M q b n T row (num M 1) p))
include P in
theorem blankBackExact3604(k m q b n T start W S:A.α):
 feval E (Arithmetic.push k (baseEraseEnv3604 A m q b n T start W S)) blankBackD3604↔
 (leP A k m→BlankBackCore3604 A P k m q b n T start W S):=by
 unfold blankBackD3604
 change (feval E _ (dle _ _)→feval E _ blankBackCoreD3604)↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 unfold blankBackCoreD3604 BlankBackCore3604
 simp only [Arithmetic.dand_eval,bitD_internal E H Q,stateTExact3346 A P,twoBitsExact3346 A P,baseEraseCellT3604,anyCellExact3540 A P,nTermEval3101 A P]
 apply and_congr Iff.rfl
 apply and_congr
 · unfold backHeadD3548
   change (∃p,feval E _ (dand _ _))↔_
   apply exists_congr
   intro p
   rw [Arithmetic.dand_eval,bitD_internal E H Q,anyHeadExact3540 A P,nTermEval3101 A P]
   rfl
 · apply and_congr Iff.rfl
   change (∀p,feval E _ (dlt _ _)→feval E _ (dle _ _)→feval E _ (zeroBitsD3548 _ _))↔_
   apply forall_congr'
   intro p
   rw [Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,zeroBitsExact3548 A P,anyCellExact3540 A P,nTermEval3101 A P]
   rfl
include P in
theorem blankBackAdvance3604(k m q b n T start e W F S:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:BaseTable3604 A P q b e W S S A.zero A.zero A.zero)
 (hq:ltP A S q)(hk:ltP A k m)(hTime:leP A (A.add start m) T)(hSize:leP A m T)
 (hCore:BlankBackCore3604 A P k m q b n T start W S):
 BlankBackCore3604 A P (A.succ k) m q b n T start W S:=by
 let row:=A.add start k
 have hi:ltP A row T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ _ hk) hTime
 obtain ⟨hs,⟨p,he,hh⟩,hL,hData⟩:=hCore
 have hp:leP A p T:=le_trans A C _ _ _ ⟨k,he⟩ hSize
 have hpne:p≠A.zero:=by
   intro heq;rw [heq,zero_add A C] at he
   rw [he] at hk
   exact lt_not_le A C _ _ hk (le_refl A C _)
 have hpos:ltP A A.zero p:=(zero_or_pos A C p).resolve_left hpne
 obtain ⟨pre,hpre⟩:= (zero_or_succ A C p).resolve_left hpne
 have hc:pairAtI M W (cellAtI M q b n T row (num M 1) p) A.zero:=(zeroPair3548 A P _ _).mpr (hData p hpos hp)
 obtain ⟨rid,hw,hwr,hmv,hst⟩:=actualBaseSelected3604 A P q b n T e W F row S S p A.zero A.zero A.zero hTrace hTable hq hi hp hs hh hc
 have hpre':p=sc M pre:=by rw [scEq3005 A P];exact hpre
 obtain ⟨_,hh',hZero,hKeep⟩:=overwriteLeft3338 A P q b n T row rid e W (num M 1) p pre A.zero
   (numeralLt3532 A P 1 5 (by decide)) (hTrace.shape row (lt_le A _ _ hi)) hw hp hh hpre' hwr hmv
 have hrow:sc M row=A.add start (A.succ k):=shiftedSucc2989 A P start k
 rw [hrow] at hst hh' hZero hKeep
 have hsum:A.add pre (A.succ k)=m:=by rw [(C).addS,←succ_add A C,←hpre,he]
 obtain ⟨h0,h1⟩:=hKeep A.zero (zero_le A C _) (Ne.symm hpne)
 refine ⟨hst,⟨pre,hsum,hh'⟩,⟨h0.mp hL.1,fun hb=>hL.2 (h1.mpr hb)⟩,?_⟩
 intro y hy hyt
 by_cases heq:y=p
 · rw [heq];exact (zeroPair3548 A P _ _).mp hZero
 · obtain ⟨h0,h1⟩:=hKeep y hyt heq
   exact ⟨fun hb=>(hData y hy hyt).1 (h0.mpr hb),fun hb=>(hData y hy hyt).2 (h1.mpr hb)⟩
include P in
theorem allBlankBack3604(m q b n T start e W F S:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:BaseTable3604 A P q b e W S S A.zero A.zero A.zero)
 (hq:ltP A S q)(hTime:leP A (A.add start m) T)(hSize:leP A m T)
 (hInit:BlankBackCore3604 A P A.zero m q b n T start W S):
 ∀k,leP A k m→BlankBackCore3604 A P k m q b n T start W S:=by
 let ρ:=baseEraseEnv3604 A m q b n T start W S
 have hb:feval E (Arithmetic.push A.zero ρ) blankBackD3604:=(blankBackExact3604 A P _ _ _ _ _ _ _ _ _).mpr (fun _=>hInit)
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) blankBackD3604):
    feval E (Arithmetic.push (A.succ k) ρ) blankBackD3604:=by
   apply (blankBackExact3604 A P _ _ _ _ _ _ _ _ _).mpr
   intro hle
   have hlt:ltP A k m:=(succ_le_lt A C _ _).mp hle
   exact blankBackAdvance3604 A P k m q b n T start e W F S hTrace hTable hq hlt hTime hSize
      ((blankBackExact3604 A P _ _ _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt))
 intro k hk
 exact (blankBackExact3604 A P _ _ _ _ _ _ _ _ _).mp (expanded_induction A C blankBackD3604 ρ hb hs k) hk
include P in
theorem actualBaseEraseExit3604(m q b n T start e W F S D:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:BaseTable3604 A P q b e W S D (num M 2) A.zero A.zero)
 (hq:ltP A S q)(hi:ltP A (A.add start m) T)(hSize:leP A (A.succ m) T)
 (hCore:BaseEraseCore3604 A P m m q b n T start W S):
 BlankBackCore3604 A P A.zero m q b n T (sc M (A.add start m)) W D:=by
 let row:=A.add start m
 obtain ⟨hs,hh,hData,hL,hR,hTail⟩:=hCore
 obtain ⟨rid,hw,hwr,hmv,hst⟩:=actualBaseSelected3604 A P q b n T e W F row S D (A.succ m) (num M 2) A.zero A.zero hTrace hTable hq hi hSize hs hh (Or.inr (Or.inr ⟨rfl,hR.1,hR.2⟩))
 obtain ⟨_,hh',hZero,hKeep⟩:=overwriteLeft3338 A P q b n T row rid e W (num M 1) (A.succ m) m A.zero
   (numeralLt3532 A P 1 5 (by decide)) (hTrace.shape row (lt_le A _ _ hi)) hw hSize hh (scEq3005 A P m).symm hwr hmv
 obtain ⟨h0,h1⟩:=hKeep A.zero (zero_le A C _) (Ne.symm ((C).noZero m))
 unfold BlankBackCore3604
 rw [(C).add0]
 refine ⟨hst,⟨m,(C).add0 _,hh'⟩,⟨h0.mp hL.1,fun hb=>hL.2 (h1.mpr hb)⟩,?_⟩
 intro p hp hpt
 by_cases he:p=A.succ m
 · rw [he];exact (zeroPair3548 A P _ _).mp hZero
 · obtain ⟨h0,h1⟩:=hKeep p hpt he
   have hOld:zeroBits3548 A P W (cellAtI M q b n T row (num M 1) p):=by
     by_cases hgt:ltP A (A.succ m) p
     · exact hTail p hgt hpt
     · have hle:=not_lt_le A C _ _ hgt
       have hlt:ltP A p (A.succ m):=(le_lt_or_eq A C _ _).mp hle |>.resolve_right he
       have hpne:p≠A.zero:=fun he=>not_lt_zero A C _ (he ▸ hp)
       obtain ⟨y,hy⟩:=(zero_or_succ A C p).resolve_left hpne
       have hym:ltP A y m:=(succ_le_lt A C _ _).mp ((lt_succ_le A C _ _).mp (hy ▸ hlt))
       rw [hy]
       exact (hData y hym).1 hym
   exact ⟨fun hb=>hOld.1 (h0.mpr hb),fun hb=>hOld.2 (h1.mpr hb)⟩
include P in
theorem actualBlankBackExit3604(m q b n T start e W F S D:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:BaseTable3604 A P q b e W S D (num M 2) A.zero (M).one)
 (hq:ltP A S q)(hi:ltP A (A.add start m) T)
 (hCore:BlankBackCore3604 A P m m q b n T start W S):
 (M).bit (stateAtI M q b n T (sc M (A.add start m)) D) W∧
 (M).bit (headAtI M q b n T (sc M (A.add start m)) (num M 1) A.zero) W∧
 ∀p,leP A p T→zeroBits3548 A P W (cellAtI M q b n T (sc M (A.add start m)) (num M 1) p):=by
 let row:=A.add start m
 obtain ⟨hs,⟨p,he,hh⟩,hL,hData⟩:=hCore
 have he':A.add m p=A.add m A.zero:=by rw [add_comm A C m p,he,(C).add0]
 have hp:=add_cancel_left A C _ _ _ he'
 subst p
 obtain ⟨rid,hw,hwr,hmv,hst⟩:=actualBaseSelected3604 A P q b n T e W F row S D A.zero (num M 2) A.zero (M).one hTrace hTable hq hi (zero_le A C _) hs hh (Or.inr (Or.inr ⟨rfl,hL.1,hL.2⟩))
 obtain ⟨y,_,hh',hm,hKeep⟩:=chosenWork3330 A P q b n T row rid e W (num M 1) A.zero A.zero (M).one
   (numeralLt3532 A P 1 5 (by decide)) (hTrace.shape row (lt_le A _ _ hi)) hw (zero_le A C _) hh hwr hmv
 have hy:y=A.zero:=moveUnique3269 A P A.zero y A.zero (M).one hm (Or.inr (Or.inl ⟨rfl,rfl⟩))
 subst y
 refine ⟨hst,hh',?_⟩
 intro p hp
 rcases zero_or_pos A C p with heq|hp'
 · subst p;exact (zeroPair3548 A P _ _).mp ((hKeep A.zero hp).1 rfl)
 · have hne:p≠A.zero:=fun he=>not_lt_zero A C _ (he ▸ hp')
   obtain ⟨h0,h1⟩:=(hKeep p hp).2 hne
   exact ⟨fun hb=>(hData p hp' hp).1 (h0.mpr hb),fun hb=>(hData p hp' hp).2 (h1.mpr hb)⟩
#print axioms blankBackExact3604
#print axioms blankBackAdvance3604
#print axioms allBlankBack3604
#print axioms actualBaseEraseExit3604
#print axioms actualBlankBackExit3604

noncomputable def baseCleanMid3604(start m:A.α):A.α:=sc M (A.add start m)
noncomputable def baseCleanEnd3604(start m:A.α):A.α:=sc M (A.add (baseCleanMid3604 A P start m) m)
include P in
theorem actualBaseCleanup3604(m q b n T start e W F h D:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hFor:BaseTable3604 A P q b e W (roundState3564 A P h 2) (roundState3564 A P h 2) (M).one A.zero (num M 2))
 (hExit:BaseTable3604 A P q b e W (roundState3564 A P h 2) (roundState3564 A P h 3) (num M 2) A.zero A.zero)
 (hBack:BaseTable3604 A P q b e W (roundState3564 A P h 3) (roundState3564 A P h 3) A.zero A.zero A.zero)
 (hRelease:BaseTable3604 A P q b e W (roundState3564 A P h 3) D (num M 2) A.zero (M).one)
 (hq:ltP A (roundState3564 A P h 2) q)(hq':ltP A (roundState3564 A P h 3) q)
 (hTime:leP A (baseCleanEnd3604 A P start m) T)(hSize:leP A (A.succ m) T)
 (hInit:BaseEraseCore3604 A P A.zero m q b n T start W (roundState3564 A P h 2)):
 let mid:=baseCleanMid3604 A P start m
 let z:=baseCleanEnd3604 A P start m
 (M).bit (stateAtI M q b n T z D) W∧
 (M).bit (headAtI M q b n T z (num M 1) A.zero) W∧
 (∀p,leP A p T→zeroBits3548 A P W (cellAtI M q b n T z (num M 1) p))∧
 (∀k,leP A k m→(M).bit (stateAtI M q b n T (A.add start k) (roundState3564 A P h 2)) W)∧
 (∀k,leP A k m→(M).bit (stateAtI M q b n T (A.add mid k) (roundState3564 A P h 3)) W):=by
 let mid:=baseCleanMid3604 A P start m
 let z:=baseCleanEnd3604 A P start m
 have h2:ltP A (A.add mid m) T:=lt_le_trans A C _ _ _ (by change ltP A (A.add mid m) (sc M (A.add mid m));rw [scEq3005 A P];exact lt_self_succ A C _) hTime
 have hmid:leP A mid T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ h2)
 have h1:ltP A (A.add start m) T:=lt_le_trans A C _ _ _ (by change ltP A (A.add start m) (sc M (A.add start m));rw [scEq3005 A P];exact lt_self_succ A C _) hmid
 have hRows:=allBaseErase3604 A P m q b n T start e W F (roundState3564 A P h 2) hTrace hFor hq (lt_le A _ _ h1) hSize hInit
 have hBackInit:=actualBaseEraseExit3604 A P m q b n T start e W F (roundState3564 A P h 2) (roundState3564 A P h 3) hTrace hExit hq h1 hSize (hRows m (le_refl A C _))
 have hRows2:=allBlankBack3604 A P m q b n T mid e W F (roundState3564 A P h 3) hTrace hBack hq' (lt_le A _ _ h2)
   (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hSize) hBackInit
 obtain ⟨hs,hh,hb⟩:=actualBlankBackExit3604 A P m q b n T mid e W F (roundState3564 A P h 3) D hTrace hRelease hq' h2 (hRows2 m (le_refl A C _))
 exact ⟨hs,hh,hb,fun k hk=>(hRows k hk).1,fun k hk=>(hRows2 k hk).1⟩
include P in
theorem baseCleanEcho3604(m q b n T start e W F h old ip:A.α)(u:Nat)(hu:u<5)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hFor:EchoTable3564 A P q b e h [2] u)(hBack:EchoTable3564 A P q b e h [3] u)
 (hq:ltP A (roundState3564 A P h 2) q)(hq':ltP A (roundState3564 A P h 3) q)
 (hTime:leP A (baseCleanEnd3604 A P start m) T)(ho:leP A old T)(hip:leP A ip (sc M n))
 (hHead:(M).bit (headAtI M q b n T start (num M u) old) W)
 (hInput:(M).bit (inputAtI M q b n T start ip) W)
 (hStates:∀k,leP A k m→(M).bit (stateAtI M q b n T (A.add start k) (roundState3564 A P h 2)) W)
 (hStates2:∀k,leP A k m→(M).bit (stateAtI M q b n T (A.add (baseCleanMid3604 A P start m) k) (roundState3564 A P h 3)) W):
 let z:=baseCleanEnd3604 A P start m
 (M).bit (headAtI M q b n T z (num M u) old) W∧
 (M).bit (inputAtI M q b n T z ip) W∧
 RowCells3572 A P q b n T start z W (num M u):=by
 let mid:=baseCleanMid3604 A P start m
 let z:=baseCleanEnd3604 A P start m
 have h2:ltP A (A.add mid m) T:=lt_le_trans A C _ _ _ (by change ltP A (A.add mid m) (sc M (A.add mid m));rw [scEq3005 A P];exact lt_self_succ A C _) hTime
 have hmid:leP A mid T:=le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ h2)
 have he:A.add start (A.succ m)=mid:=(shiftedSucc2989 A P start m).symm
 have he':A.add mid (A.succ m)=z:=(shiftedSucc2989 A P mid m).symm
 have hT:leP A (A.add start (A.succ m)) T:=he.symm ▸ hmid
 have hT':leP A (A.add mid (A.succ m)) T:=he'.symm ▸ hTime
 have hEcho:=echoWholePhase3564 A P m q b n T start e W F h old ip 2 u hu hTrace hFor hq hT hStates ho hip hHead hInput
 have hEcho2:=echoWholePhase3564 A P m q b n T mid e W F h old ip 3 u hu hTrace hBack hq' hT' hStates2 ho hip (he ▸ hEcho.1) (he ▸ hEcho.2.1)
 change (M).bit (headAtI M q b n T z (num M u) old) W∧(M).bit (inputAtI M q b n T z ip) W∧RowCells3572 A P q b n T start z W (num M u)
 exact ⟨he' ▸ hEcho2.1,he' ▸ hEcho2.2.1,rowCellsTrans3572 A P q b n T start mid z W _ (he ▸ hEcho.2.2) (he' ▸ hEcho2.2.2)⟩
#print axioms actualBaseCleanup3604
#print axioms baseCleanEcho3604

include P in
theorem twoTailEcho3604(q b n T e W F i h old ip:A.α)(u:Nat)(hu:u<5)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:EchoTable3564 A P q b e h [0,1] u)
 (hq:ltP A (roundState3564 A P h 0) q)(hq':ltP A (roundState3564 A P h 1) q)
 (hi:ltP A (sc M i) T)(ho:leP A old T)(hip:leP A ip (sc M n))
 (hs:(M).bit (stateAtI M q b n T i (roundState3564 A P h 0)) W)
 (hs':(M).bit (stateAtI M q b n T (sc M i) (roundState3564 A P h 1)) W)
 (hh:(M).bit (headAtI M q b n T i (num M u) old) W)
 (hI:(M).bit (inputAtI M q b n T i ip) W):
 (M).bit (headAtI M q b n T (sc M (sc M i)) (num M u) old) W∧
 (M).bit (inputAtI M q b n T (sc M (sc M i)) ip) W∧
 RowCells3572 A P q b n T i (sc M (sc M i)) W (num M u):=by
 have hi':ltP A i T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _) (lt_le A _ _ hi)
 obtain ⟨hh',hI',hk⟩:=actualEchoStep3564 A P q b n T e W F i h old ip [0,1] u hu hTrace hTable hi' ⟨0,by simp,hq,hs⟩ ho hip hh hI
 obtain ⟨hh'',hI'',hk'⟩:=actualEchoStep3564 A P q b n T e W F (sc M i) h old ip [0,1] u hu hTrace hTable hi ⟨1,by simp,hq',hs'⟩ ho hip hh' hI'
 exact ⟨hh'',hI'',rowCellsTrans3572 A P q b n T i (sc M i) (sc M (sc M i)) W _ hk hk'⟩
include P in
theorem baseEraseReady3604(m q b n T start W S:A.α)
 (hs:(M).bit (stateAtI M q b n T start S) W)
 (hh:(M).bit (headAtI M q b n T start (num M 1) (sc M A.zero)) W)
 (hData:∀p,ltP A p m→ oneBits3346 A P W (cellAtI M q b n T start (num M 1) (A.succ p)))
 (hL:twoBits3346 A P W (cellAtI M q b n T start (num M 1) A.zero))
 (hR:twoBits3346 A P W (cellAtI M q b n T start (num M 1) (A.succ m)))
 (hTail:∀p,ltP A (A.succ m) p→leP A p T→zeroBits3548 A P W (cellAtI M q b n T start (num M 1) p)):
 BaseEraseCore3604 A P A.zero m q b n T start W S:=by
 unfold BaseEraseCore3604
 rw [(C).add0,←scEq3005 A P A.zero]
 exact ⟨hs,hh,fun p hp=>⟨fun h=>False.elim (not_lt_zero A C _ h),fun _=>hData p hp⟩,hL,hR,hTail⟩
#print axioms twoTailEcho3604
#print axioms baseEraseReady3604
end ATG.PAResearch.D3604
