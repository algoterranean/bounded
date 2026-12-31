import MacroGeometry3635
import SourceNextFrame3627
import SourceOutFrame3627
namespace ATG.PAResearch.Z3635
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.L3253 ATG.PAResearch.ROOT3407 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595 ATG.PAResearch.Z3603 ATG.PAResearch.Z3611 ATG.PAResearch.Z3619 ATG.PAResearch.Z3627
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxHeartbeats 2200000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- The composite actual physical selected step preserves the source
-- simulation relation, including all work cells within source horizon,
-- actual source output prefix and blank physical output tail.
include P in
theorem selectedSourceBundle3635(raw:List Bool)(a0 w0 w1:Nat)
 (q b n U i e J F R da dc oa oc p T start W ip S N old:A.α)
 (H:A.α→A.α)(V:A.α→A.α→A.α)
 (ho:Offsets3523 A P da dc q (A.mul q (num M 36)) oa oc)
 (hb:∀idx,ltP A idx (beta E oa oc (A.mul q (num M 36)))→
   ((M).bit idx p↔WholeBit3531 A P (beta E oa oc (A.mul q (num M 36))) (A.mul q (num M 36)) q b e da dc oa oc idx))
 (hCode:PhysicalExpandedBits3587 A P V (beta E oa oc (A.mul q (num M 36))) p)
 (hRows:SearchCodeRows3407 A P q b e R)(hN:ltP A N q)
 (hTable:∀r,ltP A r (A.mul q (num M 36))→SearchDest3523 A P q b e R r (beta E da dc r))
 (hRank:RankLocal3229 A P q b J)(hStaticRank:RankLocal3229 A P q b R)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M selectedTag3579) ip W H V)
 (hShape:sShape M q b n U i J)(hStep:sStep M q b n U i e J F)
 (hSrc:SFrame A P q b n U i N ip J H V)(hOut:SourceOutMap3627 A P q b n U i old J V)
 (hHead:H (num M 2)=A.succ old)
 (ha:a0≤3)(hw0:w0≤2)(hw1:w1≤2)(hip:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a0) F)
 (hv0:V (num M 0) (H (num M 0))=num M w0)(hv1:V (num M 1) (H (num M 1))=num M w1)
 (hH3:H (num M 3)=A.succ (beta E oa oc (sourceAt3603 A P (A.mul N (num M 36)) (targetIndex3579 a0 w0 w1))))
 (hH4:H (num M 4)=A.succ (A.add S N))
 (hPay:leP A (selectedRowTime3603 A P start N (unaryDest3531 A q (beta E da dc (sourceAt3603 A P (A.mul N (num M 36)) (targetIndex3579 a0 w0 w1))))) T)
 (hLeft:V (num M 4) S=num M 2)(hUnary:∀h,ltP A S h→leP A h (A.add S N)→V (num M 4) h=num M 1)
 (hTail:∀h,ltP A (A.add S N) h→V (num M 4) h=A.zero)
 (hTag:OTagRows3579 raw)(hErase:OOldStateRows3603 raw)(hDest:ODestRows3595 raw)(hActions:OActionRows3595 raw):
 ∃ip' new0 new1 newO:A.α,
 let r:=sourceAt3603 A P (A.mul N (num M 36)) (targetIndex3579 a0 w0 w1)
 let z:=beta E da dc r
 let d:=unaryDest3531 A q z
 let base:=actionBase3587 A (A.succ (beta E oa oc r)) d
 let HH:=actHeads3627 A P H base S new0 new1 (A.succ newO)
 let UU:=actVAt3595 A P HH (selectedPrepV3603 A P V S N d) (sourceAct3627 A P q b e r) 6
 Frame3378 A P (num M 2202) (num M 12) n T (selectedRowTime3603 A P start N d)
  (num M (actFinal3595 (2*tagHi3603 A q z+tagLo3603 A q z))) ip' W (HH 6) UU∧
 leP A ip' (sc M n)∧SFrame A P q b n U (sc M i) z ip' J (HH 6) UU∧
 SourceOutMap3627 A P q b n U (sc M i) newO J UU∧
 (∀p',UU (num M 3) p'=V (num M 3) p')∧
 (∀p',ltP A S p'→UU (num M 4) p'=(if leP A p' (A.add S d) then num M 1 else A.zero)):=by
 let r:=sourceAt3603 A P (A.mul N (num M 36)) (targetIndex3579 a0 w0 w1)
 let z:=beta E da dc r
 let d:=unaryDest3531 A q z
 let base:=actionBase3587 A (A.succ (beta E oa oc r)) d
 have hj:targetIndex3579 a0 w0 w1<36:=by unfold targetIndex3579;omega
 have hr:ltP A r (A.mul q (num M 36)):=blockIndexRange3619 A P q N hN _ hj
 have hFields:=sourceNextFields3627 A P q b n U i N ip e J F a0 w0 w1 H V hN hShape hStep hSrc hip hInput hv0 hv1
 have hState:=sourceDestFromTable3627 A P q b n U i r e J R da dc hRank hStaticRank (hTable r hr) hFields.1
 obtain ⟨ip',new0,new1,newO,hActual,hip',hIpBit,hn0,hb0,hn1,hb1,hu0,hu1,hnO,hbO,hmO,hpre⟩:=
   actualSelectedFromSource3627 A P raw a0 q b n U i r e J F R da dc oa oc p T start W ip S N old H V
    ho hb hCode hRows hr hTrace hBase hShape (fun j hj=>⟨(hSrc.2.2 j hj).1,(hSrc.2.2 j hj).2.1⟩)
    hOut.2.1 hOut.1 hHead ha hip hInput hFields.2.1 hFields.2.2.1 hFields.2.2.2
    hH3 hH4 hPay hLeft hUnary hTag hErase hDest hActions
 let HH:=actHeads3627 A P H base S new0 new1 (A.succ newO)
 let UU:=actVAt3595 A P HH (selectedPrepV3603 A P V S N d) (sourceAct3627 A P q b e r) 6
 have hNext:=sourceNextFrame3627 A P q b n U i N ip z ip' J base S N d new0 new1 (A.succ newO) H V
   (sourceAct3627 A P q b e r) hSrc hState hIpBit hn0 hb0 hn1 hb1 hu0 hu1
 have hNewOut:=sourceOutFrame3627 A P q b n U i old newO J base S N d new0 new1 H V (sourceAct3627 A P q b e r)
   hOut hHead hnO hbO (sourceActBound3627 A P q b e R r 5 hRows hr (by decide)) hmO hpre
 refine ⟨ip',new0,new1,newO,hActual,hip',hNext,hNewOut,?_,?_⟩
 · intro pp;change UU (num M 3) pp=_
   unfold UU;rw [actStreamCode3595 A P,selectedPrepCode3603 A P]
 · intro pp hp;change UU (num M 4) pp=_
   unfold UU HH;rw [finalActState3627 A P,selectedPrepUnary3627 A P V S N d pp hUnary hTail hp]
#print axioms selectedSourceBundle3635
end ATG.PAResearch.Z3635
