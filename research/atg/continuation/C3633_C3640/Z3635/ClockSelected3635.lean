import ClockTarget3635
import SelectedBundle3635
import TargetSource3635
import RewindGeometry3635
namespace ATG.PAResearch.Z3635
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.L3253 ATG.PAResearch.ROOT3407 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595 ATG.PAResearch.Z3603 ATG.PAResearch.Z3611 ATG.PAResearch.Z3619 ATG.PAResearch.Z3627
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxHeartbeats 2400000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

noncomputable def macroSelectedTime3635(q da dc oa oc start consumed N:A.α)(a0 w0 w1:Nat):A.α:=
 let r:=sourceAt3603 A P (A.mul N (num M 36)) (targetIndex3579 a0 w0 w1)
 selectedRowTime3603 A P (selectTime3635 A start consumed N (beta E oa oc r)) N (unaryDest3531 A q (beta E da dc r))

-- End of genuine source transition, prior to live code rewind or
-- terminal verifier/release. All source simulation fields ready.
include P in
theorem actualClockSelected3635(raw:List Bool)(a0 w0 w1:Nat)
 (q b n U i e J F R da dc oa oc p T start W ip x consumed N old:A.α)
 (H:A.α→A.α)(V:A.α→A.α→A.α)
 (ho:Offsets3523 A P da dc q (A.mul q (num M 36)) oa oc)
 (hb:∀idx,ltP A idx (beta E oa oc (A.mul q (num M 36)))→
   ((M).bit idx p↔WholeBit3531 A P (beta E oa oc (A.mul q (num M 36))) (A.mul q (num M 36)) q b e da dc oa oc idx))
 (hCode:PhysicalExpandedBits3587 A P V (beta E oa oc (A.mul q (num M 36))) p)
 (hRows:SearchCodeRows3407 A P q b e R)(hN:ltP A N q)
 (hTable:∀r,ltP A r (A.mul q (num M 36))→SearchDest3523 A P q b e R r (beta E da dc r))
 (hRank:RankLocal3229 A P q b J)(hStaticRank:RankLocal3229 A P q b R)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M interpreterStart3563) ip W H V)
 (hShape:sShape M q b n U i J)(hStep:sStep M q b n U i e J F)
 (hSrc:SFrame A P q b n U i N ip J H V)(hOut:SourceOutMap3627 A P q b n U i old J V)
 (hHead:H (num M 2)=A.succ old)
 (ha:a0≤3)(hw0:w0≤2)(hw1:w1≤2)(hip:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a0) F)
 (hv0:V (num M 0) (H (num M 0))=num M w0)(hv1:V (num M 1) (H (num M 1))=num M w1)
 (hH3:H (num M 3)=A.zero)(hH4:H (num M 4)=A.succ (A.add x consumed))
 (hSep:V (num M 4) (A.succ (A.add x consumed))=num M 2)(hMarker:V (num M 3) A.zero=num M 2)
 (hLive:V (num M 4) x=num M 1)
 (hZero:∀h,ltP A x h→leP A h (A.add x consumed)→V (num M 4) h=num M 0)
 (hUnary:∀h,ltP A (A.succ (A.add x consumed)) h→leP A h (A.add (A.succ (A.add x consumed)) N)→V (num M 4) h=num M 1)
 (hTail:∀h,ltP A (A.add (A.succ (A.add x consumed)) N) h→V (num M 4) h=A.zero)
 (hPay:leP A (macroSelectedTime3635 A P q da dc oa oc start consumed N a0 w0 w1) T)
 (hClock:OClockRows3579 raw)(hSelect:OStateCheckRows3579 raw)(hSkip:OSkipRows3587 raw)
 (hTag:OTagRows3579 raw)(hErase:OOldStateRows3603 raw)(hDest:ODestRows3595 raw)(hActions:OActionRows3595 raw):
 ∃ip' newO:A.α,∃H':A.α→A.α,∃V':A.α→A.α→A.α,
 let r:=sourceAt3603 A P (A.mul N (num M 36)) (targetIndex3579 a0 w0 w1)
 let z:=beta E da dc r
 let d:=unaryDest3531 A q z
 let S:=A.succ (A.add x consumed)
 Frame3378 A P (num M 2202) (num M 12) n T (macroSelectedTime3635 A P q da dc oa oc start consumed N a0 w0 w1)
  (num M (actFinal3595 (2*tagHi3603 A q z+tagLo3603 A q z))) ip' W H' V'∧
 leP A ip' (sc M n)∧SFrame A P q b n U (sc M i) z ip' J H' V'∧
 SourceOutMap3627 A P q b n U (sc M i) newO J V'∧
 H' (num M 2)=A.succ newO∧H' (num M 3)=A.succ (beta E oa oc (A.succ r))∧H' (num M 4)=S∧
 (∀p',V' (num M 3) p'=V (num M 3) p')∧
 (∀p',ltP A S p'→V' (num M 4) p'=(if leP A p' (A.add S d) then num M 1 else A.zero))∧
 (∀p',leP A p' S→V' (num M 4) p'=spentClockV3579 A P V x (num M 4) p'):=by
 let r:=sourceAt3603 A P (A.mul N (num M 36)) (targetIndex3579 a0 w0 w1)
 let z:=beta E da dc r
 let d:=unaryDest3531 A q z
 let S:=A.succ (A.add x consumed)
 let t:=selectTime3635 A start consumed N (beta E oa oc r)
 let HH:=targetHeads3635 A P H S N (beta E oa oc r)
 let VV:=spentClockV3579 A P V x
 have hPaySel:leP A t T:=by
   apply le_trans A C _ _ _ _ hPay
   unfold macroSelectedTime3635
   rw [selectedRowTimeExact3603 A P];exact add_ge_left A _ _
 have hf:=actualClockTarget3635 A P raw a0 w0 w1 q b e R da dc oa oc p n T start ip W F x consumed N H V
    ho hb hCode hRows hN hTrace hBase ha hw0 hw1 hInput hip hH3 hH4 hSep hMarker hLive hZero hv0 hv1 hUnary hTail hPaySel hClock hSelect hSkip
 have hs:=targetSourceFrame3635 A P q b n U i N ip J S (beta E oa oc r) x H V hSrc
 have hout:=targetSourceOut3635 A P q b n U i old J x V hOut
 obtain ⟨hS,hU,hT⟩:=targetSourceState3635 A P V x consumed N hSep hUnary hTail
 have hhead:HH (num M 2)=A.succ old:=(targetHeadsLow3635 A P H S N (beta E oa oc r) 2 (by decide)).trans hHead
 have hw0':VV (num M 0) (HH (num M 0))=num M w0:=by
   rw [show HH (num M 0)=H (num M 0) from targetHeadsLow3635 A P H S N (beta E oa oc r) 0 (by decide)]
   exact (spentLow3635 A P V x _ 0 (by decide)).trans hv0
 have hw1':VV (num M 1) (HH (num M 1))=num M w1:=by
   rw [show HH (num M 1)=H (num M 1) from targetHeadsLow3635 A P H S N (beta E oa oc r) 1 (by decide)]
   exact (spentLow3635 A P V x _ 1 (by decide)).trans hv1
 obtain ⟨ip',new0,new1,newO,hActual,hip',hSrc',hOut',hCode',hState'⟩:=
  selectedSourceBundle3635 A P raw a0 w0 w1 q b n U i e J F R da dc oa oc p T t W ip S N old HH VV
    ho hb (expandedSpent3635 A P V x _ p hCode) hRows hN hTable hRank hStaticRank hTrace hf hShape hStep hs hout
    hhead ha hw0 hw1 hip hInput hw0' hw1' (targetHeadsCode3635 A P H S N (beta E oa oc r))
    (targetHeadsState3635 A P H S N (beta E oa oc r)) hPay hS hU hT hTag hErase hDest hActions
 let base:=actionBase3587 A (A.succ (beta E oa oc r)) d
 let H':=actHeads3627 A P HH base S new0 new1 (A.succ newO)
 let V':=actVAt3595 A P H' (selectedPrepV3603 A P VV S N d) (sourceAct3627 A P q b e r) 6
 have hj:targetIndex3579 a0 w0 w1<36:=by unfold targetIndex3579;omega
 have hr:ltP A r (A.mul q (num M 36)):=blockIndexRange3619 A P q N hN _ hj
 refine ⟨ip',newO,H' 6,V',hActual,hip',hSrc',hOut',?_,?_,?_,?_,hState',?_⟩
 · simp [H',actHeads3627,numEq3370 A P]
 · change H' 6 (num M 3)=_
   rw [show H' 6 (num M 3)=pairPos3587 A base (num M 6) from actHeadsCode3627 A P HH base S new0 new1 (A.succ newO) 6]
   exact selectedEndCode3635 A P q da dc oa oc r _ ho hr
 · simp [H',actHeads3627,numEq3370 A P,S]
 · intro pp;exact (hCode' pp).trans (spentLow3635 A P V x pp 3 (by decide))
 · intro pp hp;unfold V' H'
   rw [finalActState3627 A P,selectedPrepBelow3635 A P VV S N d pp hp]
#print axioms actualClockSelected3635
end ATG.PAResearch.Z3635
