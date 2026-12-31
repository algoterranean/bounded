import Scan3378
namespace ATG.PAResearch.L3378
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 3

def StdEntry3378(raw:List Bool)(q b:Nat):Prop:=
  let r:=stdScan3362 3 0 0 0 0 0 2
  beValue (stdDest3362 raw q b r)=4 ∧
  StdPair3362 raw (stdAction3362 q b r 5) 2∧
  StdPair3362 raw (stdAction3362 q b r 3) 2∧
  StdPair3362 raw (stdAction3362 q b r 9) 2

include P in
theorem entryMeasure3378(raw:List Bool)(q b:Nat)(hq:4<q)(n T W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A (num M 3) T)(hTime:leP A (num M 3) T)
    (hInit:InitCert3370 raw q b)(hEntry:StdEntry3378 raw q b):
    (M).bit (stateAtI M (num M q) (num M b) n T (num M 4) (num M 4)) W∧
    (M).bit (inputAtI M (num M q) (num M b) n T (num M 4) (M).one) W∧
    (M).bit (headAtI M (num M q) (num M b) n T (num M 4) J (M).one) W∧
    pairAtI M W (cellAtI M (num M q) (num M b) n T (num M 4) J A.zero) (num M 2):=by
  classical
  have hFrame:=initReach3370 A P raw q b (by omega) n T W F hTrace hTime hInit
  have hFrame':Frame3378 A P (num M q) (num M b) n T (num M 3) (num M 3) A.zero W
      (initHead3370 A P 3) (initCell3370 A P 3):=hFrame
  obtain ⟨hDest,hIn,hWr,hMv⟩:=hEntry
  have hInput:inputSymbolI M n A.zero (num M 0) F:=Or.inl ⟨rfl,rfl⟩
  have hIp:leP A A.zero (sc M n):=zero_le A C _
  have hSc(j:Nat)(hj:j<4):initCell3370 A P 3 (num M j) (initHead3370 A P 3 (num M j))=num M 0:=by
    simp [initHead3370,initCell3370,numEq3370 A P,show j≠4 by omega]
    rfl
  have hSc4:initCell3370 A P 3 (num M 4) (initHead3370 A P 3 (num M 4))=num M 2:=by
    simp [initHead3370,initCell3370,numEq3370 A P]
  obtain ⟨hWork,hNext,hState⟩:=scan3378 A P raw q b 3 4 0 0 0 0 0 2 n T (num M 3) A.zero W F _ _
    (by omega) (by omega) hTrace hi hFrame' hInput hIp
    (hSc 0 (by decide)) (hSc 1 (by decide)) (hSc 2 (by decide)) (hSc 3 (by decide)) hSc4 hDest
  let r:=num M (stdScan3362 3 0 0 0 0 0 2)
  let e:=embedWord2973 A raw
  have hIA:pairAtI M e (actionAtI M (num M q) (num M b) r (num M 5)) (num M 2):=by
    unfold r e;rw [actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hIn
  have hWA:pairAtI M e (actionAtI M (num M q) (num M b) r J) (num M 2):=by
    unfold r e;rw [actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hWr
  have hMA:pairAtI M e (actionAtI M (num M q) (num M b) r ((M).add (sc M (num M 5)) J)) (num M 2):=by
    unfold r e;rw [moveField3370 A P,actionNum3362 A P];exact embeddedPair3362 A P raw _ _ hMv
  obtain ⟨act,_,hact,p,_,hp,hmove⟩:=hNext
  have he:act=num M 2:=pairUnique3229 A P e _ _ _ hact hIA
  subst act
  have hp1:p=(M).one:=by
    apply inputMoveUnique3269 A P A.zero p (M).one (num M 2) (sc M n) hmove
    exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨(strictPA3085 A P _ _).mpr (by rw [scEq3005 A P];exact succ_pos A C _), (zero_add A C _).symm⟩⟩)
  subst p
  have hj:=tapeLt3370 A P 3 (by decide)
  obtain ⟨_,hh,_⟩:=hFrame.2.2 J hj
  have hh0:initHead3370 A P 3 J=A.zero:=by simp [initHead3370,numEq3370 A P]
  rw [hh0] at hh
  obtain ⟨np,_,hn,hm,hu⟩:=chosenWork3330 A P (num M q) (num M b) n T (num M 3) r e W J A.zero (num M 2) (num M 2)
    hj (hTrace.shape (num M 3) hTime) hWork (zero_le A C _) hh hWA hMA
  have hn1:np=(M).one:=moveUnique3269 A P _ _ _ _ hm (Or.inr (Or.inr ⟨rfl,(zero_add A C _).symm⟩))
  subst np
  have hNew:pairAtI M W (cellAtI M (num M q) (num M b) n T (sc M (num M 3)) J A.zero) (num M 2):=(hu A.zero (zero_le A C _)).1 rfl
  rw [scNum3370 A P] at hp hn hState hNew
  exact ⟨hState,hp,hn,hNew⟩
#print axioms entryMeasure3378
end ATG.PAResearch.L3378
