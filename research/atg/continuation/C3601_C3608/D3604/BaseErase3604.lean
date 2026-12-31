import CutDecision3604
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

def BaseRow3604(q b e W S D wr mv a w0 w1 w2 w3 w4:A.α):Prop:=
 let r:=scanRowI M S a w0 w1 w2 w3 w4
 destRel3229 A P q b e W r D∧
 pairAtI M e (actionAtI M q b r (num M 1)) wr∧
 pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) (num M 1))) mv
def BaseTable3604(q b e W S D value wr mv:A.α):Prop:=
 ∀a w0 w1 w2 w3 w4,leP A a (num M 3)→leP A w0 (num M 2)→leP A w1 (num M 2)→
 leP A w2 (num M 2)→leP A w3 (num M 2)→leP A w4 (num M 2)→w1=value→
 BaseRow3604 A P q b e W S D wr mv a w0 w1 w2 w3 w4
include P in
theorem actualBaseSelected3604(q b n T e W F i S D old value wr mv:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:BaseTable3604 A P q b e W S D value wr mv)
 (hq:ltP A S q)(hi:ltP A i T)(ho:leP A old T)
 (hs:(M).bit (stateAtI M q b n T i S) W)
 (hh:(M).bit (headAtI M q b n T i (num M 1) old) W)
 (hc:pairAtI M W (cellAtI M q b n T i (num M 1) old) value):
 ∃rid,workI M q b n T i rid e W∧
 pairAtI M e (actionAtI M q b rid (num M 1)) wr∧
 pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (num M 1))) mv∧
 (M).bit (stateAtI M q b n T (sc M i) D) W:=by
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q b n T i e W F).mp (hTrace.step i hi)
 obtain ⟨st0,_,hstU⟩:=hShape.1
 have hsB:leP A S (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hq) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hs).symm
 subst st
 obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hq)
 have hv:w1=value:=readExact3548 A P q b n T i W (num M 1) old w1 value
   (numeralLt3532 A P 1 5 (by decide)) hShape ho hh hc hread.2.1
 let rid:=scanRowI M S a w0 w1 w2 w3 w4
 obtain ⟨hDest,hwr,hmv⟩:=hTable a w0 w1 w2 w3 w4 ha hw0 hw1 hw2 hw3 hw4 hv
 obtain ⟨z,hz,hzBit,hRank⟩:=hnext
 have hActual:destRel3229 A P q b e W rid z:=⟨by rw [←scEq3005 A P];exact hz,
   fun k hk=>hRank k (lt_le A _ _ hk) ((strictPA3085 A P _ _).mpr hk)⟩
 have hr:=scanBound3237 A P S q a w0 w1 w2 w3 w4 hq ha hw0 hw1 hw2 hw3 hw4
 have he:=codeDestCopies3237 A P q b e W W rid z D hTrace.static hTrace.static hr hActual hDest
 subst z
 exact ⟨rid,hwork,hwr,hmv,hzBit⟩

-- Arbitrary represented forward erasure of the base tally.
-- Free variables k,m,q,b,n,T,start,W,S.
def baseEraseCellT3604(o:Nat)(p:PATerm):PATerm:=
 anyCellT3540 (.var (o+2)) (.var (o+3)) (.var (o+4)) (.var (o+5)) (.add (.var (o+6)) (.var o)) (nTerm3101 1) p
def baseEraseDataD3604:DFormula:=.all (.imp (dlt (.var 0) (.var 2))
 (dand (.imp (dlt (.var 0) (.var 1)) (zeroBitsD3548 (.var 8) (baseEraseCellT3604 1 (.succ (.var 0)))))
 (.imp (dle (.var 1) (.var 0)) (oneBitsD3346 (.var 8) (baseEraseCellT3604 1 (.succ (.var 0)))))))
def baseEraseTailD3604:DFormula:=.all (.imp (dlt (.succ (.var 2)) (.var 0))
 (.imp (dle (.var 0) (.var 6)) (zeroBitsD3548 (.var 8) (baseEraseCellT3604 1 (.var 0)))))
def baseEraseCoreD3604:DFormula:=
 dand (bitD (.var 7) (stateT3346 (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 6) (.var 0)) (.var 8)))
 (dand (bitD (.var 7) (anyHeadT3540 (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 6) (.var 0)) (nTerm3101 1) (.succ (.var 0))))
 (dand baseEraseDataD3604 (dand (twoBitsD3346 (.var 7) (baseEraseCellT3604 0 .zero))
 (dand (twoBitsD3346 (.var 7) (baseEraseCellT3604 0 (.succ (.var 1)))) baseEraseTailD3604))))
def baseEraseD3604:DFormula:=.imp (dle (.var 0) (.var 1)) baseEraseCoreD3604
def baseEraseEnv3604(m q b n T start W S:A.α):A.Env:=fun i=>match i with
 |0=>m|1=>q|2=>b|3=>n|4=>T|5=>start|6=>W|_=>S
def BaseEraseCore3604(k m q b n T start W S:A.α):Prop:=
 let row:=A.add start k
 (M).bit (stateAtI M q b n T row S) W∧
 (M).bit (headAtI M q b n T row (num M 1) (A.succ k)) W∧
 (∀p,ltP A p m→(ltP A p k→zeroBits3548 A P W (cellAtI M q b n T row (num M 1) (A.succ p)))∧
  (leP A k p→ oneBits3346 A P W (cellAtI M q b n T row (num M 1) (A.succ p))))∧
 twoBits3346 A P W (cellAtI M q b n T row (num M 1) A.zero)∧
 twoBits3346 A P W (cellAtI M q b n T row (num M 1) (A.succ m))∧
 (∀p,ltP A (A.succ m) p→leP A p T→zeroBits3548 A P W (cellAtI M q b n T row (num M 1) p))
include P in
theorem baseEraseExact3604(k m q b n T start W S:A.α):
 feval E (Arithmetic.push k (baseEraseEnv3604 A m q b n T start W S)) baseEraseD3604↔
 (leP A k m→BaseEraseCore3604 A P k m q b n T start W S):=by
 unfold baseEraseD3604
 change (feval E _ (dle _ _)→feval E _ baseEraseCoreD3604)↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr Iff.rfl
 unfold baseEraseCoreD3604 BaseEraseCore3604
 simp only [Arithmetic.dand_eval,bitD_internal E H Q,stateTExact3346 A P,anyHeadExact3540 A P,nTermEval3101 A P,
    twoBitsExact3346 A P,baseEraseCellT3604,anyCellExact3540 A P]
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr
 · unfold baseEraseDataD3604
   change (∀p,feval E _ (dlt _ _)→feval E _ (dand _ _))↔_
   apply forall_congr'
   intro p
   rw [Arithmetic.dlt_eval E H,Arithmetic.dand_eval]
   apply imp_congr Iff.rfl
   apply and_congr
   · change (feval E _ (dlt _ _)→feval E _ (zeroBitsD3548 _ _))↔_
     rw [Arithmetic.dlt_eval E H,zeroBitsExact3548 A P,baseEraseCellT3604,anyCellExact3540 A P,nTermEval3101 A P]
     rfl
   · change (feval E _ (dle _ _)→feval E _ (oneBitsD3346 _ _))↔_
     rw [Arithmetic.dle_eval E H,oneBitsExact3346 A P,baseEraseCellT3604,anyCellExact3540 A P,nTermEval3101 A P]
     rfl
 · apply and_congr Iff.rfl
   apply and_congr Iff.rfl
   unfold baseEraseTailD3604
   change (∀p,feval E _ (dlt _ _)→feval E _ (dle _ _)→feval E _ (zeroBitsD3548 _ _))↔_
   apply forall_congr'
   intro p
   rw [Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,zeroBitsExact3548 A P,baseEraseCellT3604,anyCellExact3540 A P,nTermEval3101 A P]
   rfl
include P in
theorem baseEraseAdvance3604(k m q b n T start e W F S:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:BaseTable3604 A P q b e W S S (M).one A.zero (num M 2))
 (hq:ltP A S q)(hk:ltP A k m)(hTime:leP A (A.add start m) T)(hSize:leP A (A.succ m) T)
 (hCore:BaseEraseCore3604 A P k m q b n T start W S):
 BaseEraseCore3604 A P (A.succ k) m q b n T start W S:=by
 let row:=A.add start k
 have hi:ltP A row T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ _ hk) hTime
 have hmT:leP A m T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hSize
 have hkT:leP A (A.succ k) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hk) hmT
 obtain ⟨hs,hh,hData,hL,hR,hTail⟩:=hCore
 have hc:pairAtI M W (cellAtI M q b n T row (num M 1) (A.succ k)) (M).one:=(onePair3540 A P _ _).mpr ((hData k hk).2 (le_refl A C _))
 obtain ⟨rid,hw,hwr,hmv,hst⟩:=actualBaseSelected3604 A P q b n T e W F row S S (A.succ k) (M).one A.zero (num M 2) hTrace hTable hq hi hkT hs hh hc
 obtain ⟨_,hh',hZero,hKeep⟩:=overwriteRight3338 A P q b n T row rid e W (num M 1) (A.succ k) A.zero
   (numeralLt3532 A P 1 5 (by decide)) (hTrace.shape row (lt_le A _ _ hi)) hw hkT hh hwr hmv
 have hrow:sc M row=A.add start (A.succ k):=shiftedSucc2989 A P start k
 rw [hrow] at hst hh' hZero hKeep
 rw [scEq3005 A P (A.succ k)] at hh'
 refine ⟨hst,hh',?_,?_,?_,?_⟩
 · intro p hp
   have hpt:leP A (A.succ p) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp) hmT
   constructor
   · intro hlt
     rcases (lt_succ_cases A C p k).mp hlt with hlt|he
     · have hne:A.succ p≠A.succ k:=fun he=>lt_not_le A C _ _ hlt ((C).inj _ _ he ▸ le_refl A C _)
       obtain ⟨h0,h1⟩:=hKeep _ hpt hne
       exact ⟨fun hb=>((hData p hp).1 hlt).1 (h0.mpr hb),fun hb=>((hData p hp).1 hlt).2 (h1.mpr hb)⟩
     · subst p;exact (zeroPair3548 A P _ _).mp hZero
   · intro hge
     have hlt:ltP A k p:=(succ_le_lt A C _ _).mp hge
     have hne:A.succ p≠A.succ k:=fun he=>lt_not_le A C _ _ hlt ((C).inj _ _ he ▸ le_refl A C _)
     obtain ⟨h0,h1⟩:=hKeep _ hpt hne
     exact ⟨fun hb=>((hData p hp).2 (lt_le A _ _ hlt)).1 (h0.mpr hb),h1.mp ((hData p hp).2 (lt_le A _ _ hlt)).2⟩
 · obtain ⟨h0,h1⟩:=hKeep A.zero (zero_le A C _) (Ne.symm ((C).noZero k))
   exact ⟨h0.mp hL.1,fun hb=>hL.2 (h1.mpr hb)⟩
 · have hne:A.succ m≠A.succ k:=fun he=>lt_not_le A C _ _ hk ((C).inj _ _ he ▸ le_refl A C _)
   obtain ⟨h0,h1⟩:=hKeep _ hSize hne
   exact ⟨h0.mp hR.1,fun hb=>hR.2 (h1.mpr hb)⟩
 · intro p hp hpt
   have hne:p≠A.succ k:=by
     intro he
     have hb:leP A (A.succ k) (A.succ m):=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hk) (lt_le A _ _ (lt_self_succ A C _))
     exact lt_not_le A C _ _ hp (he.symm ▸ hb)
   obtain ⟨h0,h1⟩:=hKeep p hpt hne
   exact ⟨fun hb=>(hTail p hp hpt).1 (h0.mpr hb),fun hb=>(hTail p hp hpt).2 (h1.mpr hb)⟩
include P in
theorem allBaseErase3604(m q b n T start e W F S:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:BaseTable3604 A P q b e W S S (M).one A.zero (num M 2))
 (hq:ltP A S q)(hTime:leP A (A.add start m) T)(hSize:leP A (A.succ m) T)
 (hInit:BaseEraseCore3604 A P A.zero m q b n T start W S):
 ∀k,leP A k m→BaseEraseCore3604 A P k m q b n T start W S:=by
 let ρ:=baseEraseEnv3604 A m q b n T start W S
 have hb:feval E (Arithmetic.push A.zero ρ) baseEraseD3604:=(baseEraseExact3604 A P _ _ _ _ _ _ _ _ _).mpr (fun _=>hInit)
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) baseEraseD3604):
    feval E (Arithmetic.push (A.succ k) ρ) baseEraseD3604:=by
   apply (baseEraseExact3604 A P _ _ _ _ _ _ _ _ _).mpr
   intro hle
   have hlt:ltP A k m:=(succ_le_lt A C _ _).mp hle
   exact baseEraseAdvance3604 A P k m q b n T start e W F S hTrace hTable hq hlt hTime hSize
      ((baseEraseExact3604 A P _ _ _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt))
 intro k hk
 exact (baseEraseExact3604 A P _ _ _ _ _ _ _ _ _).mp (expanded_induction A C baseEraseD3604 ρ hb hs k) hk
#print axioms actualBaseSelected3604
#print axioms baseEraseExact3604
#print axioms baseEraseAdvance3604
#print axioms allBaseErase3604
end ATG.PAResearch.D3604
