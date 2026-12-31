import CarryWidth3418
import CarryAll3506
namespace ATG.PAResearch.L3506
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
open ATG.PAResearch.L3410 ATG.PAResearch.L3418 ATG.PAResearch.L3434 ATG.PAResearch.L3426
local notation "J" => num M 3
local notation "K" => num M 2


include P in
theorem carryWidthAny3506(raw:List Bool)(q b:Nat)(hs:22<q)
    (n T i h capHead W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)(ho:leP A h T)
    (hSt:(M).bit (stateAtI M (num M q) (num M b) n T i (num M 22)) W)
    (hHead:(M).bit (headAtI M (num M q) (num M b) n T i J h) W)
    (hCandidateHead:(M).bit (headAtI M (num M q) (num M b) n T i K capHead) W)
    (hCandidateRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i K capHead) (num M 2))
    (hCapHead:leP A capHead T)
    (hTable:StdCarryWidth3418 raw q b):
    let q':=num M q
    let b':=num M b
    (M).bit (headAtI M q' b' n T (sc M i) J (sc M h)) W∧
    ∀p,leP A p T→
       ((M).bit (cellAtI M q' b' n T i J p) W↔(M).bit (cellAtI M q' b' n T (sc M i) J p) W)∧
       ((M).bit (sc M (cellAtI M q' b' n T i J p)) W↔(M).bit (sc M (cellAtI M q' b' n T (sc M i) J p)) W):=by
  let q':=num M q
  let b':=num M b
  let e:=embedWord2973 A raw
  let S:=num M 22
  have hSL:ltP A S q':=numLt3362 A P 22 q hs
  have hShape:=hTrace.shape i (lt_le A _ _ hi)
  obtain ⟨st,hst,hstBit,hLive,_⟩:=(dynStepExact M q' b' n T i e W F).mp (hTrace.step i hi)
  obtain ⟨p,_,hstU⟩:=hShape.1
  have hsB:leP A S (sc M q'):=le_trans A C _ _ _ (lt_le A _ _ hSL) (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _))
  have he:st=S:=((hstU st hst).mp hstBit).trans ((hstU S hsB).mp hSt).symm
  subst st
  obtain ⟨ip,hip,hib,a,ha,ha',w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩:=hLive ((strictPA3085 A P _ _).mpr hSL)
  obtain ⟨old2,hold2,hOld2,hVal2⟩:=hread.2.2.1
  obtain ⟨p,_,_,hp2⟩:=(hShape.2.2 K (lt_le A _ _ (tapeLt3370 A P 2 (by decide))) ((strictPA3085 A P _ _).mpr (tapeLt3370 A P 2 (by decide)))).1
  have he2:old2=capHead:=((hp2 old2 hold2).mp hOld2).trans ((hp2 _ hCapHead).mp hCandidateHead).symm
  subst old2
  have he2:w2=num M 2:=pairUnique3229 A P W _ _ _ hVal2 hCandidateRead
  subst w2
  obtain ⟨old,hold,hOld,hVal⟩:=hread.2.2.2.1
  obtain ⟨p,_,_,hp⟩:=(hShape.2.2 J (lt_le A _ _ (tapeLt3370 A P 3 (by decide))) ((strictPA3085 A P _ _).mpr (tapeLt3370 A P 3 (by decide)))).1
  have he:old=h:=((hp old hold).mp hOld).trans ((hp h ho).mp hHead).symm
  subst old
  obtain ⟨aa,haa,ea⟩:=finiteIndex2973 A P a 3 ha
  obtain ⟨v0,hv0,e0⟩:=finiteIndex2973 A P w0 2 hw0
  obtain ⟨v1,hv1,e1⟩:=finiteIndex2973 A P w1 2 hw1
  obtain ⟨v3,hv3,e3⟩:=finiteIndex2973 A P w3 2 hw3
  obtain ⟨v4,hv4,e4⟩:=finiteIndex2973 A P w4 2 hw4
  subst a;subst w0;subst w1;subst w3;subst w4
  let r:=stdScan3362 22 aa v0 v1 2 v3 v4
  have hScan:scanRowI M S (num M aa) (num M v0) (num M v1) (num M 2) (num M v3) (num M v4)=num M r:=scanNum3362 A P 22 aa v0 v1 2 v3 v4
  rw [hScan] at hwork
  obtain ⟨hW,hM⟩:=hTable aa v0 v1 v3 v4 haa hv0 hv1 hv3 hv4
  have hwr:pairAtI M e (actionAtI M q' b' (num M r) J) (num M v3):=by
    rw [actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hW
  have hmv:pairAtI M e (actionAtI M q' b' (num M r) ((M).add (sc M (num M 5)) J)) (num M 2):=by
    rw [moveField3370 A P,actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hM
  obtain ⟨new,_,hNew,hm,hCells⟩:=chosenWork3330 A P q' b' n T i (num M r) e W J h (num M v3) (num M 2)
    (tapeLt3370 A P 3 (by decide)) hShape hwork ho hHead hwr hmv
  have he:new=sc M h:=moveUnique3269 A P h new (sc M h) (num M 2) hm (Or.inr (Or.inr ⟨rfl,rfl⟩))
  subst new
  refine ⟨hNew,fun p hp=>?_⟩
  by_cases he:p=h
  · subst p
    exact pairBits3269 A P W W _ _ (num M v3) hVal ((hCells h ho).1 rfl)
  · exact (hCells p hp).2 he

-- Literal carry overflow row: candidate marker is unchanged, width
-- head advances and actual measured-width cells stay fixed.
include P in
theorem overflowMarker3506(raw:List Bool)(q b:Nat)(hq:28<q)
 (n T i ip W F x width:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hi:ltP A i T)(hWidth:leP A (sc M width) T)(hip:leP A ip (sc M n))
 (hFrame:CarryFrame3506 A P (num M q) (num M b) n T i W x width width ip)
 (hWidthHead:(M).bit (headAtI M (num M q) (num M b) n T i J width) W)
 (hWidthTable:StdCarryWidth3418 raw q b)
 (hTable:∀a:Nat,a≤3→StdVerifyRow3410 raw q b 22 a 2 28 2 1 1):
 EchoFrame3426 A P (num M q) (num M b) n T i (sc M i) W (num M 28) ip (sc M width)∧
 (M).bit (headAtI M (num M q) (num M b) n T (sc M i) J (sc M width)) W∧
 ∀p,leP A p T→
   ((M).bit (cellAtI M (num M q) (num M b) n T i J p) W↔(M).bit (cellAtI M (num M q) (num M b) n T (sc M i) J p) W)∧
   ((M).bit (sc M (cellAtI M (num M q) (num M b) n T i J p)) W↔(M).bit (sc M (cellAtI M (num M q) (num M b) n T (sc M i) J p)) W):=by
 obtain ⟨a,ha,hSym⟩:=inputSymbolExists3434 A P n ip F hip
 have hEcho:EchoFrame3426 A P (num M q) (num M b) n T i i W (num M 22) ip (sc M width):=
  ⟨hFrame.1,hFrame.2.1,hFrame.2.2.1,fun _ _=>⟨Iff.rfl,Iff.rfl⟩⟩
 have hStep:=echoStep3426 A P raw q b 22 a 2 28 1 1 (by omega) (by omega)
   n T i i ip ip (sc M width) (sc M width) W F hTrace hi hWidth hip hSym
   hFrame.2.2.2.2.1 hEcho (hTable a ha)
   (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)) (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩))
 have hW:leP A width T:=le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)) hWidth
 exact ⟨hStep,carryWidthAny3506 A P raw q b (by omega) n T i width (sc M width) W F hTrace hi hW
   hFrame.1 hWidthHead hFrame.2.2.1 hFrame.2.2.2.2.1 hWidth hWidthTable⟩

#print axioms carryWidthAny3506
#print axioms overflowMarker3506
end ATG.PAResearch.L3506
