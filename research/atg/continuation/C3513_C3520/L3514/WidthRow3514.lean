import Overflow3506
namespace ATG.PAResearch.L3514
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
open ATG.PAResearch.L3410 ATG.PAResearch.L3418 ATG.PAResearch.L3434 ATG.PAResearch.L3426 ATG.PAResearch.L3506
local notation "J" => num M 3
local notation "K" => num M 2


-- Fixed selected state/candidate trit; actual width action echoes
-- selected trit and leaves width head at same position.
def StdWidthEcho3514(raw:List Bool)(q b s tr:Nat):Prop:=
 ∀a w0 w1 w3 w4:Nat,a≤3→w0≤2→w1≤2→w3≤2→w4≤2→
 let r:=stdScan3362 s a w0 w1 tr w3 w4
 StdPair3362 raw (stdAction3362 q b r 3) w3∧
 StdPair3362 raw (stdAction3362 q b r 9) 1

include P in
theorem widthEcho3514(raw:List Bool)(q b s tr:Nat)(hs:s<q)
    (n T i h capHead W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A i T)(ho:leP A h T)
    (hSt:(M).bit (stateAtI M (num M q) (num M b) n T i (num M s)) W)
    (hHead:(M).bit (headAtI M (num M q) (num M b) n T i J h) W)
    (hCandidateHead:(M).bit (headAtI M (num M q) (num M b) n T i K capHead) W)
    (hCandidateRead:pairAtI M W (cellAtI M (num M q) (num M b) n T i K capHead) (num M tr))
    (hCapHead:leP A capHead T)
    (hTable:StdWidthEcho3514 raw q b s tr):
    let q':=num M q
    let b':=num M b
    (M).bit (headAtI M q' b' n T (sc M i) J h) W∧
    ∀p,leP A p T→
       ((M).bit (cellAtI M q' b' n T i J p) W↔(M).bit (cellAtI M q' b' n T (sc M i) J p) W)∧
       ((M).bit (sc M (cellAtI M q' b' n T i J p)) W↔(M).bit (sc M (cellAtI M q' b' n T (sc M i) J p)) W):=by
  let q':=num M q
  let b':=num M b
  let e:=embedWord2973 A raw
  let S:=num M s
  have hSL:ltP A S q':=numLt3362 A P s q hs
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
  have he2:w2=num M tr:=pairUnique3229 A P W _ _ _ hVal2 hCandidateRead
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
  let r:=stdScan3362 s aa v0 v1 tr v3 v4
  have hScan:scanRowI M S (num M aa) (num M v0) (num M v1) (num M tr) (num M v3) (num M v4)=num M r:=scanNum3362 A P s aa v0 v1 tr v3 v4
  rw [hScan] at hwork
  obtain ⟨hW,hM⟩:=hTable aa v0 v1 v3 v4 haa hv0 hv1 hv3 hv4
  have hwr:pairAtI M e (actionAtI M q' b' (num M r) J) (num M v3):=by
    rw [actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hW
  have hmv:pairAtI M e (actionAtI M q' b' (num M r) ((M).add (sc M (num M 5)) J)) (num M 1):=by
    rw [moveField3370 A P,actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hM
  obtain ⟨new,_,hNew,hm,hCells⟩:=chosenWork3330 A P q' b' n T i (num M r) e W J h (num M v3) (num M 1)
    (tapeLt3370 A P 3 (by decide)) hShape hwork ho hHead hwr hmv
  have he:new=h:=moveUnique3269 A P h new h (num M 1) hm (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩))
  subst new
  refine ⟨hNew,fun p hp=>?_⟩
  by_cases he:p=h
  · subst p
    exact pairBits3269 A P W W _ _ (num M v3) hVal ((hCells h ho).1 rfl)
  · exact (hCells p hp).2 he

#print axioms widthEcho3514
end ATG.PAResearch.L3514
