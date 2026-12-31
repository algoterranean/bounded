import SourceSchedule3627
namespace ATG.PAResearch.Z3627
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3362 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3555 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595 ATG.PAResearch.Z3603 ATG.PAResearch.Z3619 ATG.PAResearch.ROOT3407
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxHeartbeats 2000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- Physical selected-source-row execution, using actual historical source
-- step relations on a separate represented source trace, rather than
-- supplying six hypothetical movement functions as premises.
include P in
theorem actualSelectedFromSource3627(raw:List Bool)(a0:Nat)
 (q b n U i r e J F R da dc oa oc p T start W ip S N old:A.α)
 (H:A.α→A.α)(V:A.α→A.α→A.α)
 (ho:Offsets3523 A P da dc q (A.mul q (num M 36)) oa oc)
 (hb:∀idx,ltP A idx (beta E oa oc (A.mul q (num M 36)))→
   ((M).bit idx p↔WholeBit3531 A P (beta E oa oc (A.mul q (num M 36))) (A.mul q (num M 36)) q b e da dc oa oc idx))
 (hCode:PhysicalExpandedBits3587 A P V (beta E oa oc (A.mul q (num M 36))) p)
 (hRows:SearchCodeRows3407 A P q b e R)(hr:ltP A r (A.mul q (num M 36)))
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M selectedTag3579) ip W H V)
 (hShape:sShape M q b n U i J)(hFrame:∀j,ltP A j (num M 2)→leP A (H j) U∧(M).bit (sHeadAt M q b n U i j (H j)) J)
 (hOld:leP A old U)(hOldBit:(M).bit (sOutLen M q b n U i old) J)
 (hHead:H (num M 2)=A.succ old)
 (ha:a0≤3)(hip:leP A ip (sc M n))(hInput:inputSymbolI M n ip (num M a0) F)
 (hNext:sNextInput M q b n U i r ip e J)(hWork:sNextWork M q b n U i r e J)(hOut:sNextOut M q b n U i r e J)
 (hH3:H (num M 3)=A.succ (beta E oa oc r))(hH4:H (num M 4)=A.succ (A.add S N))
 (hPay:leP A (selectedRowTime3603 A P start N (unaryDest3531 A q (beta E da dc r))) T)
 (hLeft:V (num M 4) S=num M 2)(hUnary:∀h,ltP A S h→leP A h (A.add S N)→V (num M 4) h=num M 1)
 (hTag:OTagRows3579 raw)(hErase:OOldStateRows3603 raw)(hDest:ODestRows3595 raw)(hActions:OActionRows3595 raw):
 ∃ip' new0 new1 newO:A.α,
 let z:=beta E da dc r
 let d:=unaryDest3531 A q z
 let base:=actionBase3587 A (A.succ (beta E oa oc r)) d
 let HH:=actHeads3627 A P H base S new0 new1 (A.succ newO)
 let UU:=actVAt3595 A P HH (selectedPrepV3603 A P V S N d) (sourceAct3627 A P q b e r) 6
 Frame3378 A P (num M 2202) (num M 12) n T (selectedRowTime3603 A P start N d)
  (num M (actFinal3595 (2*tagHi3603 A q z+tagLo3603 A q z))) ip' W (HH 6) UU∧
 leP A ip' (sc M n)∧(M).bit (sInputAt M q b n U (sc M i) ip') J∧
 leP A new0 U∧(M).bit (sHeadAt M q b n U (sc M i) (num M 0) new0) J∧
 leP A new1 U∧(M).bit (sHeadAt M q b n U (sc M i) (num M 1) new1) J∧
 sWorkUpdate M q b n U i (num M 0) (H (num M 0)) (num M (sourceAct3627 A P q b e r 0)) J∧
 sWorkUpdate M q b n U i (num M 1) (H (num M 1)) (num M (sourceAct3627 A P q b e r 1)) J∧
 leP A newO U∧(M).bit (sOutLen M q b n U (sc M i) newO) J∧
 ((sourceAct3627 A P q b e r 5=0∧newO=old)∨(0<sourceAct3627 A P q b e r 5∧newO=sc M old∧((M).bit (sOutBit M q b n U (sc M i) old) J↔sourceAct3627 A P q b e r 5=2)))∧
 (∀j,leP A j U→ltI M j old→((M).bit (sOutBit M q b n U i j) J↔(M).bit (sOutBit M q b n U (sc M i) j) J)):=by
 let z:=beta E da dc r
 let d:=unaryDest3531 A q z
 let pp:=A.succ (beta E oa oc r)
 let base:=actionBase3587 A pp d
 let uu:=actionHi3603 A P q b e r
 let vv:=actionLo3603 A P q b e r
 let tu:=tagHi3603 A q z
 let tv:=tagLo3603 A q z
 have hLayout:=actualSkipLayout3603 A P V q b e R da dc oa oc p r ho hb hCode hRows hr
 obtain ⟨ip',new0,new1,newO,a',hInputs,hIM,hMoves,hip',hIpBit,hn0,hb0,hn1,hb1,hu0,hu1,hnO,hbO,hmO,hpre⟩:=
   actualSourceSchedule3627 A P q b n U i r e J F R ip old base S H a0 hRows hr hShape hFrame hOld hOldBit hHead ha hip hInput hNext hWork hOut
 let HH:=actHeads3627 A P H base S new0 new1 (A.succ newO)
 let ips:=inputSchedule3627 A ip ip'
 let aa:=scanSchedule3627 a0 a'
 have hTerminal:2*tu+tv≠0→d=A.zero:=by
   intro ht
   unfold d unaryDest3531
   by_cases h:ltP A z q
   · have hz:z≠q:=fun he=>lt_irrefl A C _ (he ▸ h)
     have hs:z≠A.succ q:=fun he=>lt_not_le A C _ _ (lt_self_succ A C _) (lt_le A _ _ (he ▸ h))
     exact False.elim (ht (by simp [tu,tv,tagHi3603,tagLo3603,hz,hs]))
   · simp [h]
 have hActual:=actualSelectedRow3603 A P raw a0 tu tv aa uu vv n T start W F pp S N d ips HH H V hTrace
   hBase ha hInput hip hH3 hH4 hPay hLayout hLeft hUnary hTerminal hTag hErase hDest
   (actHeadsStart3627 A P H base S new0 new1 (A.succ newO))
   (fun j _=>actHeadsCode3627 A P H base S new0 new1 (A.succ newO) j)
   hInputs hIM hMoves hActions
 exact ⟨ip',new0,new1,newO,hActual,hip',hIpBit,hn0,hb0,hn1,hb1,hu0,hu1,hnO,hbO,hmO,hpre⟩
#print axioms actualSelectedFromSource3627
end ATG.PAResearch.Z3627
