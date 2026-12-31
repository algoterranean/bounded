import PhaseTableTransfer3362
import Initial3029
namespace ATG.PAResearch.L3370
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Physical frame in a genuine represented history, with actual heads
-- and ALL represented tape cells (not only a selected stage tape).
def Frame3370(q b n T row state W:A.α)(H:A.α→A.α)(V:A.α→A.α→A.α):Prop:=
  (M).bit (stateAtI M q b n T row state) W∧
  (M).bit (inputAtI M q b n T row A.zero) W∧
  ∀j,ltP A j (num M 5)→leP A (H j) T∧
    (M).bit (headAtI M q b n T row j (H j)) W∧
    ∀p,leP A p T→pairAtI M W (cellAtI M q b n T row j p) (V j p)

include P in
theorem blankFrame3370(q b n T e W F:A.α)(h:PrefixGood3253 A P q b n T T e W F):
    Frame3370 A P q b n T A.zero A.zero W (fun _=>A.zero) (fun _ _=>A.zero):=by
  have h0:=(initialExact3029 M q b n T e W F).mp h.init
  refine ⟨h0.1,h0.2.1,?_⟩
  intro j hj
  have hJ:=h0.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)
  exact ⟨zero_le A C _,hJ.1,hJ.2⟩

include P in
theorem actualReadUnique3370(q b n T row j x y W:A.α)
    (hs:shapeI2997 M q b n T row W)(hj:ltP A j (num M 5))
    (hx:readI M q b n T row j x W)(hy:readI M q b n T row j y W):x=y:=by
  obtain ⟨p,hp,hpb,hx⟩:=hx
  obtain ⟨p',hp',hp'b,hy⟩:=hy
  obtain ⟨s,_,_,hh⟩:=(hs.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
  have he:p=p':=((hh p hp).mp hpb).trans ((hh p' hp').mp hp'b).symm
  subst p'
  exact pairUnique3229 A P W _ _ _ hx hy

include P in
theorem tapeLt3370(j:Nat)(hj:j<5):ltP A (num M j) (num M 5):=numLt3362 A P j 5 hj

-- Actual liveI extraction for a frame whose input and all five work
-- scans are zero. Destination certified by the exact raw code bits.
-- Returns actual selected workI and nextInputI; no chosen-row premise.
include P in
theorem zeroScan3370(raw:List Bool)(q b s dst:Nat)(n T row W F:A.α)(H:A.α→A.α)(V:A.α→A.α→A.α)
    (hs:s<q)(hdst:dst≤q+1)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A row T)
    (hFrame:Frame3370 A P (num M q) (num M b) n T row (num M s) W H V)
    (hScan:∀j,ltP A j (num M 5)→V j (H j)=A.zero)
    (hDest:beValue (stdDest3362 raw q b (stdScan3362 s 0 0 0 0 0 0))=dst):
    let r:=num M (stdScan3362 s 0 0 0 0 0 0)
    workI M (num M q) (num M b) n T row r (embedWord2973 A raw) W∧
    nextInputI M (num M q) (num M b) n T row r A.zero (embedWord2973 A raw) W∧
    (M).bit (stateAtI M (num M q) (num M b) n T (sc M row) (num M dst)) W:=by
  let q' := num M q
  let b' := num M b
  let e := embedWord2973 A raw
  let s' := num M s
  have hShape:=hTrace.shape row (lt_le A _ _ hi)
  obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q' b' n T row e W F).mp (hTrace.step row hi)
  obtain ⟨st0,_,hstU⟩:=hShape.1
  have hsl:ltP A s' q':=numLt3362 A P s q hs
  have hsb:leP A s' (sc M q'):=le_trans A C _ _ _ (lt_le A _ _ hsl) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
  have he:st=s':=((hstU st hst).mp hstBit).trans ((hstU s' hsb).mp hFrame.1).symm
  subst st
  obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hsl)
  obtain ⟨x,hx,hxB⟩:=hShape.2.1
  have hip0:ip=A.zero:=((hxB ip hip).mp hib).trans ((hxB A.zero (zero_le A C _)).mp hFrame.2.1).symm
  subst ip
  have ha0:a=A.zero:=inputSymbolUnique3269 A P n A.zero a A.zero F ha' (Or.inl ⟨rfl,rfl⟩)
  subst a
  have hz(j:A.α)(hj:ltP A j (num M 5)):readI M q' b' n T row j A.zero W:=by
    obtain ⟨hh,hhB,hc⟩:=hFrame.2.2 j hj
    refine ⟨H j,hh,hhB,?_⟩
    have hv:=hc (H j) hh
    rwa [hScan j hj] at hv
  rcases hread with ⟨r0,r1,r2,r3,r4⟩
  have h0:=actualReadUnique3370 A P q' b' n T row (num M 0) w0 A.zero W hShape (tapeLt3370 A P 0 (by decide)) r0 (hz _ (tapeLt3370 A P 0 (by decide)))
  have h1:=actualReadUnique3370 A P q' b' n T row (num M 1) w1 A.zero W hShape (tapeLt3370 A P 1 (by decide)) r1 (hz _ (tapeLt3370 A P 1 (by decide)))
  have h2:=actualReadUnique3370 A P q' b' n T row (num M 2) w2 A.zero W hShape (tapeLt3370 A P 2 (by decide)) r2 (hz _ (tapeLt3370 A P 2 (by decide)))
  have h3:=actualReadUnique3370 A P q' b' n T row (num M 3) w3 A.zero W hShape (tapeLt3370 A P 3 (by decide)) r3 (hz _ (tapeLt3370 A P 3 (by decide)))
  have h4:=actualReadUnique3370 A P q' b' n T row (num M 4) w4 A.zero W hShape (tapeLt3370 A P 4 (by decide)) r4 (hz _ (tapeLt3370 A P 4 (by decide)))
  subst w0;subst w1;subst w2;subst w3;subst w4
  have hrNum:scanRowI M s' A.zero A.zero A.zero A.zero A.zero A.zero=num M (stdScan3362 s 0 0 0 0 0 0):=scanNum3362 A P s 0 0 0 0 0 0
  have hrBound:=scanBound3237 A P s' q' A.zero A.zero A.zero A.zero A.zero A.zero hsl ha hw0 hw1 hw2 hw3 hw4
  rw [hrNum] at hnext hwork hni hrBound
  let r:=num M (stdScan3362 s 0 0 0 0 0 0)
  have hRankE:Eval M (fun i=>if i=0 then q' else b') (fun _=>W) rankFormula:=by
    have hr:=hTrace.static.1;rw [renameSformula_eval] at hr;exact hr
  have hRank:RankLocal3229 A P q' b' W:=(rankExact3229 A P _ _ _).mp hRankE
  have hTarget:=embeddedDest3362 A P raw W q b _ dst hdst hRank hDest
  obtain ⟨st,hst,hstBit,hRankBits⟩:=hnext
  have hActual:destRel3229 A P q' b' e W r st:=⟨by rw [←scEq3005 A P];exact hst,
    fun j hj=>hRankBits j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)⟩
  have hEq:=codeDestCopies3237 A P q' b' e W W r st (num M dst) hTrace.static hTrace.static hrBound hActual hTarget
  exact ⟨hwork,hni,hEq ▸ hstBit⟩

-- Generic exact frame propagation for the actual selected physical row,
-- with explicit bit-write and head-move laws. Every untouched cell
-- retains both physical bits; input head stays at left marker.
include P in
theorem frameAdvance3370(q b n T i r e W s s':A.α)
    (H H' wr mv:A.α→A.α)(V V':A.α→A.α→A.α)
    (hFrame:Frame3370 A P q b n T i s W H V)
    (hShape:shapeI2997 M q b n T i W)
    (hState:(M).bit (stateAtI M q b n T (sc M i) s') W)
    (hInput:nextInputI M q b n T i r A.zero e W)
    (hIAct:pairAtI M e (actionAtI M q b r (num M 5)) (M).one)
    (hWork:workI M q b n T i r e W)
    (hWr:∀j,ltP A j (num M 5)→pairAtI M e (actionAtI M q b r j) (wr j))
    (hMv:∀j,ltP A j (num M 5)→pairAtI M e (actionAtI M q b r ((M).add (sc M (num M 5)) j)) (mv j))
    (hHead:∀j,ltP A j (num M 5)→moveI M (H j) (H' j) (mv j))
    (hNew:∀j p,ltP A j (num M 5)→leP A p T→
      (p=H j→V' j p=wr j)∧(p≠H j→V' j p=V j p)):
    Frame3370 A P q b n T (sc M i) s' W H' V':=by
  obtain ⟨act,hact,hactB,new,hnew,hnewB,hmove⟩:=hInput
  have he:act=(M).one:=pairUnique3229 A P e _ _ _ hactB hIAct
  subst act
  have hnew0:new=A.zero:=inputMoveUnique3269 A P A.zero new A.zero (M).one (sc M n) hmove (Or.inr (Or.inl ⟨rfl,rfl⟩))
  subst new
  refine ⟨hState,hnewB,?_⟩
  intro j hj
  obtain ⟨ho,hob,hCells⟩:=hFrame.2.2 j hj
  obtain ⟨new,hn,hnb,hm,hu⟩:=chosenWork3330 A P q b n T i r e W j (H j) (wr j) (mv j)
    hj hShape hWork ho hob (hWr j hj) (hMv j hj)
  have hEq:new=H' j:=moveUnique3269 A P _ _ _ _ hm (hHead j hj)
  subst new
  refine ⟨hn,hnb,?_⟩
  intro p hp
  by_cases he:p=H j
  · rw [(hNew j p hj hp).1 he];exact (hu p hp).1 he
  · rw [(hNew j p hj hp).2 he]
    have hh:=(hu p hp).2 he
    exact (pairTransport3245 A P W W _ _ (V j p) hh.1 hh.2).mp (hCells p hp)

#print axioms blankFrame3370
#print axioms actualReadUnique3370
#print axioms zeroScan3370
#print axioms frameAdvance3370
end ATG.PAResearch.L3370
