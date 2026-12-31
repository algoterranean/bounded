import Boundary3643
namespace ATG.PAResearch.Z3643
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.ROOT3407 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595 ATG.PAResearch.Z3603 ATG.PAResearch.Z3611 ATG.PAResearch.Z3619 ATG.PAResearch.Z3627 ATG.PAResearch.Z3635
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxHeartbeats 2400000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

include P in
theorem actualBoundaryStep3643(raw:List Bool)
 (q b n U i e J F R da dc oa oc p T t W N ip old base cap x:A.α)
 (H:A.α→A.α)(V:A.α→A.α→A.α)
 (ho:Offsets3523 A P da dc q (A.mul q (num M 36)) oa oc)
 (hb:∀idx,ltP A idx (beta E oa oc (A.mul q (num M 36)))→
   ((M).bit idx p↔WholeBit3531 A P (beta E oa oc (A.mul q (num M 36))) (A.mul q (num M 36)) q b e da dc oa oc idx))
 (hRows:SearchCodeRows3407 A P q b e R)
 (hTable:∀r,ltP A r (A.mul q (num M 36))→SearchDest3523 A P q b e R r (beta E da dc r))
 (hRank:RankLocal3229 A P q b J)(hStaticRank:RankLocal3229 A P q b R)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hShape:sShape M q b n U i J)(hStep:sStep M q b n U i e J F)
 (hLiveNext:¬(M).bit (sStateAt M q b n U (sc M i) q) J∧¬(M).bit (sStateAt M q b n U (sc M i) (sc M q)) J)
 (hB:MacroBoundary3643 A P q b n U i e J T t W N ip old base cap x (beta E oa oc (A.mul q (num M 36))) p H V)
 (hi:ltP A i cap)
 (hPay:leP A (A.add t (macroCost3643 A P q (beta E oa oc (A.mul q (num M 36))) cap)) T)
 (hClock:OClockRows3579 raw)(hSelect:OStateCheckRows3579 raw)(hSkip:OSkipRows3587 raw)
 (hTag:OTagRows3579 raw)(hErase:OOldStateRows3603 raw)(hDest:ODestRows3595 raw)(hActions:OActionRows3595 raw)(hRew:rewRows3611 raw):
 ∃t' N' ip' old' x':A.α,∃H':A.α→A.α,∃V':A.α→A.α→A.α,
 leP A t' (A.add t (macroCost3643 A P q (beta E oa oc (A.mul q (num M 36))) cap))∧
 MacroBoundary3643 A P q b n U (sc M i) e J T t' W N' ip' old' base cap x' (beta E oa oc (A.mul q (num M 36))) p H' V':=by
 obtain ⟨a0,w0,w1,ha,hw0,hw1,hInput,hv0,hv1⟩:=sourceScanStandard3643 A P q b n U i N ip J F H V hB.source hShape hB.hip
 let r:=sourceAt3603 A P (A.mul N (num M 36)) (targetIndex3579 a0 w0 w1)
 let z:=beta E da dc r
 let L:=beta E oa oc (A.mul q (num M 36))
 let S:=A.succ (A.add x i)
 let t':=rewindTime3635 A (macroSelectedTime3635 A P q da dc oa oc t i N a0 w0 w1) (beta E oa oc (A.succ r))
 have hr:ltP A r (A.mul q (num M 36)):=blockIndexRange3619 A P q N hB.live _ (by unfold targetIndex3579;omega)
 have hFields:=sourceNextFields3627 A P q b n U i N ip e J F a0 w0 w1 H V hB.live hShape hStep hB.source hB.hip hInput hv0 hv1
 have hDestBit:=sourceDestFromTable3627 A P q b n U i r e J R da dc hRank hStaticRank (hTable r hr) hFields.1
 change (M).bit (sStateAt M q b n U (sc M i) z) J at hDestBit
 have hNextLive:ltP A z q:=by
   by_contra hn
   have hge:leP A q z:=not_lt_le A C _ _ hn
   rcases (le_lt_or_eq A C _ _).mp hge with hlt|he
   · have hz:leP A z (A.succ q):=(hTable r hr).1
     have he':z=A.succ q:=((le_lt_or_eq A C _ _).mp hz).resolve_left (fun hlt'=>lt_not_le A C _ _ hlt' ((succ_le_lt A C _ _).mpr hlt))
     have hEq:z=sc M q:=he'.trans (scEq3005 A P q).symm
     have hBit':(M).bit (sStateAt M q b n U (sc M i) (sc M q)) J:=(congrArg (fun v:A.α=>(M).bit (sStateAt M q b n U (sc M i) v) J) hEq) ▸ hDestBit
     exact hLiveNext.2 hBit'
   · have hBit':(M).bit (sStateAt M q b n U (sc M i) q) J:=(congrArg (fun v:A.α=>(M).bit (sStateAt M q b n U (sc M i) v) J) he.symm) ▸ hDestBit
     exact hLiveNext.1 hBit'
 have hbnd:leP A t' (A.add t (macroCost3643 A P q L cap)):=actualMacroBound3643 A P q da dc oa oc t i N cap a0 w0 w1 ho hB.live (lt_le A _ _ hi) ha hw0 hw1
 have hEnd:leP A t' T:=le_trans A C _ _ _ hbnd hPay
 obtain ⟨hx,hUnit,hZero,hSep⟩:=clockImageLive3643 A P V base cap i x hB.clock hi
 have hS:S=A.succ (A.add base cap):=by unfold S;rw [hB.clock.1]
 have hHead:H (num M 4)=S:=hB.head4.trans hS.symm
 have hUnary:∀h,ltP A S h→leP A h (A.add S N)→V (num M 4) h=num M 1:=by rw [hS];exact hB.unary
 have hTail:∀h,ltP A (A.add S N) h→V (num M 4) h=A.zero:=by rw [hS];exact hB.tail
 obtain ⟨ip',old',H',V',hF,hip',hSrc',hOut',hH2,hH3,hH4,hCode',hState',hBelow⟩:=
   actualLiveMacro3635 A P raw a0 w0 w1 q b n U i e J F R da dc oa oc p T t W ip x i N old H V
    ho hb hB.code hRows hB.live hTable hRank hStaticRank hTrace hB.physical hShape hStep hB.source hB.output hB.head2
    ha hw0 hw1 hB.hip hInput hv0 hv1 hB.head3 hHead hSep hB.marker hUnit hZero hUnary hTail hNextLive hB.right hEnd
    hClock hSelect hSkip hTag hErase hDest hActions hRew
 obtain ⟨x',_,hClock'⟩:=clockImageAdvance3643 A P V V' base cap i x hB.clock hi hBelow
 have hCodeNext:PhysicalExpandedBits3587 A P V' L p:=by
   intro j idx hj he;rw [hCode'];exact hB.code j idx hj he
 have hClockNext:ClockImage3643 A P V' base cap (sc M i) x':=by rw [scEq3005 A P];exact hClock'
 have hUnary':∀h,ltP A (A.succ (A.add base cap)) h→leP A h (A.add (A.succ (A.add base cap)) z)→V' (num M 4) h=num M 1:=by
   rw [←hS];intro h hp hle
   have hh:=hState' h hp
   change V' (num M 4) h=(if leP A h (A.add S z) then num M 1 else A.zero) at hh
   rw [if_pos hle] at hh;exact hh
 have hTail':∀h,ltP A (A.add (A.succ (A.add base cap)) z) h→V' (num M 4) h=A.zero:=by
   rw [←hS];intro h hp
   have hh:=hState' h (le_lt_trans A C _ _ _ (add_ge_left A _ _) hp)
   change V' (num M 4) h=(if leP A h (A.add S z) then num M 1 else A.zero) at hh
   rw [if_neg (fun he=>lt_not_le A C _ _ hp he)] at hh;exact hh
 exact ⟨t',z,ip',old',x',H',V',hbnd,⟨hF,hSrc',hOut',hip',hNextLive,hH2,hH3,hH4.trans hS,hCodeNext,
   (hCode' _).trans hB.marker,(hCode' _).trans hB.right,hClockNext,hUnary',hTail'⟩⟩
#print axioms actualBoundaryStep3643
end ATG.PAResearch.Z3643
