import ClockSelected3635
import LiveRewind3635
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

include P in
theorem actualLiveMacro3635(raw:List Bool)(a0 w0 w1:Nat)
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
 (hNextLive:ltP A (beta E da dc (sourceAt3603 A P (A.mul N (num M 36)) (targetIndex3579 a0 w0 w1))) q)
 (hCodeRight:V (num M 3) (A.succ (beta E oa oc (A.mul q (num M 36))))=num M 2)
 (hPay:leP A (rewindTime3635 A (macroSelectedTime3635 A P q da dc oa oc start consumed N a0 w0 w1)
   (beta E oa oc (A.succ (sourceAt3603 A P (A.mul N (num M 36)) (targetIndex3579 a0 w0 w1))))) T)
 (hClock:OClockRows3579 raw)(hSelect:OStateCheckRows3579 raw)(hSkip:OSkipRows3587 raw)
 (hTag:OTagRows3579 raw)(hErase:OOldStateRows3603 raw)(hDest:ODestRows3595 raw)(hActions:OActionRows3595 raw)(hRew:rewRows3611 raw):
 ∃ip' newO:A.α,∃H':A.α→A.α,∃V':A.α→A.α→A.α,
 let r:=sourceAt3603 A P (A.mul N (num M 36)) (targetIndex3579 a0 w0 w1)
 let z:=beta E da dc r
 let d:=unaryDest3531 A q z
 let S:=A.succ (A.add x consumed)
 Frame3378 A P (num M 2202) (num M 12) n T (rewindTime3635 A (macroSelectedTime3635 A P q da dc oa oc start consumed N a0 w0 w1) (beta E oa oc (A.succ r)))
  (num M 182) ip' W H' V'∧
 leP A ip' (sc M n)∧SFrame A P q b n U (sc M i) z ip' J H' V'∧
 SourceOutMap3627 A P q b n U (sc M i) newO J V'∧
 H' (num M 2)=A.succ newO∧H' (num M 3)=A.zero∧H' (num M 4)=S∧
 (∀p',V' (num M 3) p'=V (num M 3) p')∧
 (∀p',ltP A S p'→V' (num M 4) p'=(if leP A p' (A.add S z) then num M 1 else A.zero))∧
 (∀p',leP A p' S→V' (num M 4) p'=spentClockV3579 A P V x (num M 4) p'):=by
 let r:=sourceAt3603 A P (A.mul N (num M 36)) (targetIndex3579 a0 w0 w1)
 let z:=beta E da dc r
 let d:=unaryDest3531 A q z
 let S:=A.succ (A.add x consumed)
 let t:=macroSelectedTime3635 A P q da dc oa oc start consumed N a0 w0 w1
 let off:=beta E oa oc (A.succ r)
 have hPaySel:leP A t T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C t))
  (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ ((succ_le_lt A C _ _).mp hPay)))
 obtain ⟨ip',newO,H',V',hActual,hip',hSrc',hOut',hH2,hH3',hH4',hCode',hState',hBelow⟩:=
   actualClockSelected3635 A P raw a0 w0 w1 q b n U i e J F R da dc oa oc p T start W ip x consumed N old H V
    ho hb hCode hRows hN hTable hRank hStaticRank hTrace hBase hShape hStep hSrc hOut hHead ha hw0 hw1 hip hInput
    hv0 hv1 hH3 hH4 hSep hMarker hLive hZero hUnary hTail hPaySel hClock hSelect hSkip hTag hErase hDest hActions
 change ltP A z q at hNextLive
 have hz:z≠q:=fun he=>lt_irrefl A C _ (he ▸ hNextLive)
 have hzs:z≠A.succ q:=fun he=>lt_not_le A C _ _ (lt_self_succ A C _) (lt_le A _ _ (he ▸ hNextLive))
 have hTag0:actFinal3595 (2*tagHi3603 A q z+tagLo3603 A q z)=1190:=by simp [tagHi3603,tagLo3603,hz,hzs,actFinal3595]
 change Frame3378 A P (num M 2202) (num M 12) n T t (num M (actFinal3595 (2*tagHi3603 A q z+tagLo3603 A q z))) ip' W H' V' at hActual
 rw [hTag0] at hActual
 have hj:targetIndex3579 a0 w0 w1<36:=by unfold targetIndex3579;omega
 have hr:ltP A r (A.mul q (num M 36)):=blockIndexRange3619 A P q N hN _ hj
 have hOff:leP A off (beta E oa oc (A.mul q (num M 36))):=
   offsetsMono3531 A P _ da dc q oa oc ho _ _ ((succ_le_lt A C _ _).mpr hr) (le_refl A C _)
 have hCodeNew:PhysicalExpandedBits3587 A P V' (beta E oa oc (A.mul q (num M 36))) p:=by
   intro j idx hj he;rw [hCode'];exact hCode j idx hj he
 have hRewind:=actualLiveRewind3635 A P raw n T t ip' W F (beta E oa oc (A.mul q (num M 36))) p off H' V'
   hTrace hActual hip' hH3' hOff hCodeNew ((hCode' _).trans hMarker) ((hCode' _).trans hCodeRight) hPay hRew
 have hSrcNew:=rewindSourceFrame3635 A P q b n U (sc M i) z ip' J H' V' hSrc'
 have hdz:d=z:=by unfold d unaryDest3531; simp [hNextLive]
 refine ⟨ip',newO,atHead3555 A P H' 3 A.zero,V',hRewind,hip',hSrcNew,hOut',?_,?_,?_,hCode',?_,hBelow⟩
 · simpa [atHead3555,numEq3370 A P] using hH2
 · simp [atHead3555]
 · simpa [atHead3555,numEq3370 A P] using hH4'
 · intro pp hp
   have hh:=hState' pp hp
   change V' (num M 4) pp=(if leP A pp (A.add S d) then num M 1 else A.zero) at hh
   rw [hdz] at hh;exact hh
#print axioms actualLiveMacro3635
end ATG.PAResearch.Z3635
