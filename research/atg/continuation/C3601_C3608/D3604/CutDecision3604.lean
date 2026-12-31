import CutHistory3604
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

open Arithmetic (beta)

include P in
theorem actualCutRounds3604(h q B n T start e W F m ip h3 h4 x:A.α)
 (hTrace:PrefixGood3253 A P q B n T T e W F)(hqEq:q=globalQ3532 A P h)
 (hTables:∀j,ltP A j h→∀parity:Bool,(∃z,j=A.add (A.mul (num M 2) z) (num M (if parity then 1 else 0)))→
   InitTables3596 A P q B e W j parity∧BlockTables3580 A P q B e W j parity∧TailTables3588 A P q B e W j (roundState3564 A P (A.succ j) 0) parity)
 (hm:leP A (num M 2) m)
 (hTime:leP A (A.add start (A.add (A.mul (num M 9) x) (A.mul (num M 5) h))) T)
 (hX:leP A (A.succ x) T)(hM:leP A (A.succ m) T)(hip:leP A ip (sc M n))(hh3:leP A h3 T)(hh4:leP A h4 T)
 (hBase:∀p,ltP A p m→ oneBits3346 A P W (cellAtI M q B n T start (num M 1) (A.succ p)))
 (hLeft:twoBits3346 A P W (cellAtI M q B n T start (num M 1) A.zero))
 (hRight:twoBits3346 A P W (cellAtI M q B n T start (num M 1) (A.succ m)))
 (hInit:RoundFrame3596 A P q B n T start start W (roundState3564 A P A.zero 0) x ip h3 h4 false):
 ∃a b c d,HistBody3604 A P h x m a b c d∧
 (∀j,leP A j h→RoundStage3596 A P j a b c d q B n T start W ip h3 h4)∧
 (beta E a b h=A.zero↔leP A (A.succ (A.succ x)) (A.succ (ATG.PAResearch.L3321.powRun A P m h)))∧
 leP A (A.add start (beta E c d h)) T:=by
 have hm':ltP A A.zero m:=lt_le_trans A C _ _ _ (numeralLt3532 A P 0 2 (by decide)) hm
 obtain ⟨a,b,c,d,hHistory⟩:=actualHistories3604 A P h x m hm'
 obtain ⟨hx,ht,hHist⟩:=hHistory
 have hStages:=actualBoundedRoundStages3596 A P h a b c d q B n T start e W F m ip h3 h4 x hTrace hqEq hTables hHist hx ht hm hTime hX hM hip hh3 hh4 hBase hLeft hRight hInit
 have hFloor:=ATG.PAResearch.ROOT3527.floorWatchThreshold3527 A P x m a b h hx (fun j hj=>let ⟨r,hr,_⟩:=hHist j hj;⟨r,hr⟩)
 exact ⟨a,b,c,d,⟨hx,ht,hHist⟩,hStages,hFloor,allStageTimeBound3596 A P h a b c d x m start T hm hx ht hHist hTime h (le_refl A C _)⟩
#print axioms actualCutRounds3604

-- Tail states are the same arithmetic rectangle at j=h, p=0..3.
noncomputable def finalDest3604(q h:A.α)(allow:Bool):A.α:=
 if allow then roundState3564 A P h 1 else sc M q
def FinalRow3604(q b e W h:A.α)(parity allow:Bool)(a w0 w1 w2 w3 w4:A.α):Prop:=
 let rid:=scanRowI M (roundState3564 A P h 0) a w0 w1 w2 w3 w4
 destRel3229 A P q b e W rid (finalDest3604 A P q h allow)∧
 (allow=true→pairAtI M e (actionAtI M q b rid (srcLane3540 A P parity)) A.zero∧
  pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (srcLane3540 A P parity))) A.zero)
def FinalTable3604(q b e W h:A.α)(parity allow:Bool):Prop:=
 ∀a w0 w1 w2 w3 w4,leP A a (num M 3)→leP A w0 (num M 2)→leP A w1 (num M 2)→
 leP A w2 (num M 2)→leP A w3 (num M 2)→leP A w4 (num M 2)→
 (if parity then w2 else w0)=(if allow then num M 2 else (M).one)→FinalRow3604 A P q b e W h parity allow a w0 w1 w2 w3 w4
include P in
theorem actualFinalSelected3604(q b n T e W F i h:A.α)(parity allow:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:FinalTable3604 A P q b e W h parity allow)
 (hq:ltP A (roundState3564 A P h 0) q)(hi:ltP A i T)(hOne:leP A (sc M A.zero) T)
 (hs:(M).bit (stateAtI M q b n T i (roundState3564 A P h 0)) W)
 (hh:(M).bit (headAtI M q b n T i (srcLane3540 A P parity) (sc M A.zero)) W)
 (hc:pairAtI M W (cellAtI M q b n T i (srcLane3540 A P parity) (sc M A.zero)) (if allow then num M 2 else (M).one)):
 ∃rid,workI M q b n T i rid e W∧
 (allow=true→pairAtI M e (actionAtI M q b rid (srcLane3540 A P parity)) A.zero∧
  pairAtI M e (actionAtI M q b rid ((M).add (sc M (num M 5)) (srcLane3540 A P parity))) A.zero)∧
 (M).bit (stateAtI M q b n T (sc M i) (finalDest3604 A P q h allow)) W:=by
 let S:=roundState3564 A P h 0
 have hShape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q b n T i e W F).mp (hTrace.step i hi)
 obtain ⟨st0,_,hstU⟩:=hShape.1
 have hsB:leP A S (sc M q):=le_trans A C _ _ _ (lt_le A _ _ hq) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
 have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hs).symm
 subst st
 obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hq)
 have hv:(if parity then w2 else w0)=(if allow then num M 2 else (M).one):=by
   cases parity
   · exact readExact3548 A P q b n T i W (num M 0) (sc M A.zero) w0 _ (numeralLt3532 A P 0 5 (by decide)) hShape hOne hh hc hread.1
   · exact readExact3548 A P q b n T i W (num M 2) (sc M A.zero) w2 _ (numeralLt3532 A P 2 5 (by decide)) hShape hOne hh hc hread.2.2.1
 let rid:=scanRowI M S a w0 w1 w2 w3 w4
 obtain ⟨hDest,hAct⟩:=hTable a w0 w1 w2 w3 w4 ha hw0 hw1 hw2 hw3 hw4 hv
 obtain ⟨z,hz,hzBit,hRank⟩:=hnext
 have hActual:destRel3229 A P q b e W rid z:=⟨by rw [←scEq3005 A P];exact hz,
   fun k hk=>hRank k (lt_le A _ _ hk) ((strictPA3085 A P _ _).mpr hk)⟩
 have hr:=scanBound3237 A P S q a w0 w1 w2 w3 w4 hq ha hw0 hw1 hw2 hw3 hw4
 have he:=codeDestCopies3237 A P q b e W W rid z (finalDest3604 A P q h allow) hTrace.static hTrace.static hr hActual hDest
 subst z
 exact ⟨rid,hwork,hAct,hzBit⟩
include P in
theorem finalReject3604(q b n T original i e W F h x ip h3 h4:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:FinalTable3604 A P q b e W h parity false)
 (hq:ltP A (roundState3564 A P h 0) q)(hi:ltP A i T)(hOne:leP A (sc M A.zero) T)
 (hx:ltP A A.zero x)
 (hFrame:RoundFrame3596 A P q b n T original i W (roundState3564 A P h 0) x ip h3 h4 parity):
 (M).bit (stateAtI M q b n T (sc M i) (sc M q)) W:=by
 obtain ⟨hs,_,hSrc,_,_,_,_,_,_,_,_,_⟩:=hFrame
 have hc:=hSrc.2.1 A.zero hx
 rw [←scEq3005 A P A.zero] at hc
 obtain ⟨_,_,_,hst⟩:=actualFinalSelected3604 A P q b n T e W F i h parity false hTrace hTable hq hi hOne hs hSrc.1 ((onePair3540 A P _ _).mpr hc)
 exact hst
include P in
theorem finalZeroActive3604(q b n T original i e W F h ip h3 h4:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:FinalTable3604 A P q b e W h parity true)
 (hq:ltP A (roundState3564 A P h 0) q)(hi:ltP A i T)(hOne:leP A (sc M A.zero) T)
 (hFrame:RoundFrame3596 A P q b n T original i W (roundState3564 A P h 0) A.zero ip h3 h4 parity):
 (M).bit (stateAtI M q b n T (sc M i) (roundState3564 A P h 1)) W∧
 (M).bit (headAtI M q b n T (sc M i) (srcLane3540 A P parity) A.zero) W∧
 twoBits3346 A P W (cellAtI M q b n T (sc M i) (srcLane3540 A P parity) A.zero)∧
 ∀p,ltP A A.zero p→leP A p T→zeroBits3548 A P W (cellAtI M q b n T (sc M i) (srcLane3540 A P parity) p):=by
 obtain ⟨hs,_,hSrc,hTail,_,_,_,_,_,_,_,_⟩:=hFrame
 have hc:=hSrc.2.2.2
 rw [←scEq3005 A P A.zero] at hc
 obtain ⟨rid,hw,hAct,hst⟩:=actualFinalSelected3604 A P q b n T e W F i h parity true hTrace hTable hq hi hOne hs hSrc.1 (Or.inr (Or.inr ⟨rfl,hc.1,hc.2⟩))
 obtain ⟨hwr,hmv⟩:=hAct rfl
 obtain ⟨_,hh,hZero,hKeep⟩:=overwriteLeft3338 A P q b n T i rid e W (srcLane3540 A P parity) (sc M A.zero) A.zero A.zero
   (srcLaneLegal3540 A P parity) (hTrace.shape i (lt_le A _ _ hi)) hw hOne hSrc.1 rfl hwr hmv
 have hNe:A.zero≠sc M A.zero:=by rw [scEq3005 A P];exact Ne.symm ((C).noZero _)
 obtain ⟨h0,h1⟩:=hKeep A.zero (zero_le A C _) hNe
 refine ⟨hst,hh,⟨h0.mp hSrc.2.2.1.1,fun hb=>hSrc.2.2.1.2 (h1.mpr hb)⟩,?_⟩
 intro p hp hpt
 by_cases he:p=sc M A.zero
 · rw [he];exact (zeroPair3548 A P _ _).mp hZero
 · have hp':leP A (A.succ A.zero) p:=(succ_le_lt A C _ _).mpr hp
   rcases (le_lt_or_eq A C _ _).mp hp' with hlt|heq
   · obtain ⟨h0,h1⟩:=hKeep p hpt he
     exact ⟨fun hb=>(hTail p hlt hpt).1 (h0.mpr hb),fun hb=>(hTail p hlt hpt).2 (h1.mpr hb)⟩
   · exact False.elim (he (heq.symm.trans (scEq3005 A P A.zero).symm))
include P in
theorem finalZeroClear3604(q b n T original i e W F h ip h3 h4:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:FinalTable3604 A P q b e W h parity true)
 (hExit:WipeExitTable3556 A P q b e W (roundState3564 A P h 1) (roundState3564 A P h 2) parity)
 (hq:ltP A (roundState3564 A P h 0) q)(hq':ltP A (roundState3564 A P h 1) q)
 (hi:ltP A (sc M i) T)(hOne:leP A (sc M A.zero) T)
 (hFrame:RoundFrame3596 A P q b n T original i W (roundState3564 A P h 0) A.zero ip h3 h4 parity):
 (M).bit (stateAtI M q b n T (sc M (sc M i)) (roundState3564 A P h 2)) W∧
 (M).bit (headAtI M q b n T (sc M (sc M i)) (srcLane3540 A P parity) A.zero) W∧
 ∀p,leP A p T→zeroBits3548 A P W (cellAtI M q b n T (sc M (sc M i)) (srcLane3540 A P parity) p):=by
 have hi':ltP A i T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _) (lt_le A _ _ hi)
 obtain ⟨hst,hh,hl,hz⟩:=finalZeroActive3604 A P q b n T original i e W F h ip h3 h4 parity hTrace hTable hq hi' hOne hFrame
 exact actualWipeExit3556 A P q b n T e W F (sc M i) (roundState3564 A P h 1) (roundState3564 A P h 2) parity hTrace hExit hq' hi hst hh hl hz
#print axioms actualFinalSelected3604
#print axioms finalReject3604
#print axioms finalZeroActive3604
#print axioms finalZeroClear3604
end ATG.PAResearch.D3604
