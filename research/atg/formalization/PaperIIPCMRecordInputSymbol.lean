import PaperIIPCMRecordSlices
import PaperIIPCMRecordHeadStep

/-! Native exact selected symbol for a supplied one-hot input head.
The raw record is pairRaw F head, where F excludes the terminal marker.
The head must have its genuine width including both physical walls.
All slicing offsets are unary, bounded by the supplied physical word. -/
namespace ATG.PaperII.PCMRecordInputSymbol
open PaperI.Native PCMKernelClosure PCMRecordLocal PCMRecordHot
open PCMRecordSlices PCMRecordHeadStep
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

def expectedHead (w:Word):Word:=left w++[false,false]
def headGuard (w:Word):Bool:=hotField (pairRaw (expectedHead w) (right w))
def inputIndex (w:Word):Word:=List.replicate ((right w).findIdx id) true
def beforeData (w:Word):Word:=predWord (inputIndex w)
def endIndex (w:Word):Word:=left w++[false]
def atLeft (w:Word):Bool:=eqConst [] (inputIndex w)
def atEnd (w:Word):Bool:=lengthEq (pairRaw (inputIndex w) (endIndex w))
def pickedBit (w:Word):Word:=takeBy (fun _=>[false]) (dropBy beforeData left) w
def trueBit (w:Word):Bool:=eqConst [true] (pickedBit w)
def dataHead (w:Word):Bool:=!atLeft w && !atEnd w

def symbolTests (a:Nat) (w:Word):Bool:=
  if a=0 then atLeft w
  else if a=3 then atEnd w
  else if a=1 then dataHead w && !trueBit w
  else if a=2 then dataHead w && trueBit w
  else false

def inputSymbolCheck (a:Nat) (w:Word):Bool:=headGuard w && symbolTests a w

theorem expectedHead_rep : WRep expectedHead :=
  ProducerClockFields.append_rep _ _ PCMLeft.left_rep (ProducerBasic.const_rep [false,false])
theorem headGuard_rep : BRep headGuard := by
  unfold headGuard
  exact PCMBooleanComp.boolComp hotField (fun w=>pairRaw (expectedHead w) (right w)) hotField_rep
    (PCMPairFull.pair expectedHead right expectedHead_rep PCMRight.right_rep)
theorem inputIndex_rep : WRep inputIndex := by
  unfold inputIndex
  exact PCMWordCompFull.wordComp (fun w=>List.replicate (w.findIdx id) true) right hotIndex_rep PCMRight.right_rep
theorem beforeData_rep : WRep beforeData := by
  unfold beforeData
  exact PCMWordCompFull.wordComp predWord inputIndex predWord_rep inputIndex_rep
theorem endIndex_rep : WRep endIndex :=
  ProducerClockFields.append_rep _ _ PCMLeft.left_rep (ProducerBasic.const_rep [false])
theorem atLeft_rep : BRep atLeft := by
  unfold atLeft
  exact PCMBooleanComp.boolComp (eqConst []) inputIndex (eqConst_rep []) inputIndex_rep
theorem atEnd_rep : BRep atEnd := by
  unfold atEnd
  exact PCMBooleanComp.boolComp lengthEq (fun w=>pairRaw (inputIndex w) (endIndex w)) lengthEq_rep
    (PCMPairFull.pair inputIndex endIndex inputIndex_rep endIndex_rep)
theorem pickedBit_rep : WRep pickedBit := by
  unfold pickedBit
  exact takeBy_rep _ _ (ProducerBasic.const_rep [false]) (dropBy_rep _ _ beforeData_rep PCMLeft.left_rep)
theorem trueBit_rep : BRep trueBit := by
  unfold trueBit
  exact PCMBooleanComp.boolComp (eqConst [true]) pickedBit (eqConst_rep [true]) pickedBit_rep
theorem dataHead_rep : BRep dataHead :=
  PCMConjunctionFull.conjunction _ _ (PCMBooleanClosure.complement _ atLeft_rep)
    (PCMBooleanClosure.complement _ atEnd_rep)

theorem false_rep : BRep (fun _=>false) := by
  have h:=PCMBooleanComp.boolComp _ _ (eqConst_rep [true]) (ProducerBasic.const_rep [])
  simpa [eqConst] using h

theorem symbolTests_rep (a:Nat) : BRep (symbolTests a) := by
  by_cases h0:a=0
  · exact (show BRep (symbolTests a) from by
      have he:symbolTests a=atLeft:=by funext w;rw [symbolTests,if_pos h0]
      rw [he];exact atLeft_rep)
  · by_cases h3:a=3
    · have he:symbolTests a=atEnd:=by funext w;rw [symbolTests,if_neg h0,if_pos h3]
      rw [he];exact atEnd_rep
    · by_cases h1:a=1
      · have he:symbolTests a=(fun w=>dataHead w && !trueBit w):=by funext w;rw [symbolTests,if_neg h0,if_neg h3,if_pos h1]
        rw [he]
        exact PCMConjunctionFull.conjunction _ _ dataHead_rep (PCMBooleanClosure.complement _ trueBit_rep)
      · by_cases h2:a=2
        · have he:symbolTests a=(fun w=>dataHead w && trueBit w):=by funext w;rw [symbolTests,if_neg h0,if_neg h3,if_neg h1,if_pos h2]
          rw [he];exact PCMConjunctionFull.conjunction _ _ dataHead_rep trueBit_rep
        · have he:symbolTests a=(fun _=>false):=by funext w;rw [symbolTests,if_neg h0,if_neg h3,if_neg h1,if_neg h2]
          rw [he];exact false_rep

theorem inputSymbolCheck_rep (a:Nat):BRep (inputSymbolCheck a) :=
  PCMConjunctionFull.conjunction _ _ headGuard_rep (symbolTests_rep a)


#print axioms inputSymbolCheck_rep

theorem headGuard_exact (F H:Word) :
    headGuard (pairRaw F H)=(decodeHot (F.length+2) H).isSome := by
  unfold headGuard expectedHead
  rw [left_pair,right_pair,hotField_exact]
  simp

theorem inputIndex_exact (F H:Word) (h:Nat) (hh:decodeHot (F.length+2) H=some h) :
    inputIndex (pairRaw F H)=List.replicate h true := by
  obtain ⟨hb,rfl⟩:=decodeHot_exact.mp hh
  simp [inputIndex,right_pair,oneHot_findIdx hb]

theorem walls_exact (F H:Word) (h:Nat) (hh:decodeHot (F.length+2) H=some h) :
    atLeft (pairRaw F H)=decide (h=0) ∧
    atEnd (pairRaw F H)=decide (h=F.length+1) := by
  unfold atLeft atEnd eqConst lengthEq endIndex
  rw [inputIndex_exact F H h hh,left_pair,right_pair,left_pair]
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp
  · apply Bool.eq_iff_iff.mpr
    simp

theorem pickedBit_exact (F H:Word) (h:Nat) (hh:decodeHot (F.length+2) H=some h)
    (h0:0<h) (hn:h≤F.length) : pickedBit (pairRaw F H)=[F.getD (h-1) false] := by
  let w:=pairRaw F H
  have hI : (beforeData w).length=h-1 := by
    unfold beforeData w
    rw [inputIndex_exact F H h hh,predWord_unary,List.length_replicate]
  have hdrop : dropBy beforeData left w=F.drop (h-1) := by
    rw [dropBy_exact _ _ _ (by rw [hI];simp [w,left_pair];omega),hI]
    simp [w,left_pair]
  have hlen : 1≤(dropBy beforeData left w).length := by
    rw [hdrop,List.length_drop]
    omega
  unfold pickedBit
  rw [takeBy_exact _ _ _ (by simpa using hlen),hdrop]
  have hj:h-1<F.length:=by omega
  simp only [List.length_cons, List.length_nil, Nat.zero_add]
  rw [List.drop_eq_getElem_cons (l:=F) (i:=h-1) hj]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj, List.take]

theorem symbolTests_exact (F H:Word) (h a:Nat) (hh:decodeHot (F.length+2) H=some h) :
    symbolTests a (pairRaw F H)=true ↔ inputSymbol F h=a := by
  have hb: h<F.length+2:=(decodeHot_exact.mp hh).1
  obtain ⟨hL,hR⟩:=walls_exact F H h hh
  unfold symbolTests dataHead inputSymbol
  rw [hL,hR]
  by_cases hz:h=0
  · simp [hz]
    omega
  · by_cases hn:h≤F.length
    · have he:h≠F.length+1:=by omega
      have hp:=pickedBit_exact F H h hh (Nat.pos_of_ne_zero hz) hn
      unfold trueBit eqConst
      rw [hp]
      cases hbit:F.getD (h-1) false <;> simp [hz,hn,he,hbit,bitNat] <;> omega
    · have he:h=F.length+1:=by omega
      simp [hz,hn,he]
      omega

/-- On the same literal record the checker accepts exactly a genuine
physical input head with the requested scanned symbol. -/
theorem inputSymbolCheck_exact (F H:Word) (a:Nat) :
    inputSymbolCheck a (pairRaw F H)=true ↔
      ∃ h,decodeHot (F.length+2) H=some h ∧ inputSymbol F h=a := by
  unfold inputSymbolCheck
  rw [headGuard_exact,Bool.and_eq_true]
  cases hh:decodeHot (F.length+2) H with
  | none=>simp
  | some h=>simp [symbolTests_exact F H h a hh]

#print axioms expectedHead_rep
#print axioms headGuard_rep
#print axioms inputIndex_rep
#print axioms beforeData_rep
#print axioms endIndex_rep
#print axioms atLeft_rep
#print axioms atEnd_rep
#print axioms pickedBit_rep
#print axioms trueBit_rep
#print axioms dataHead_rep
#print axioms false_rep
#print axioms symbolTests_rep
#print axioms inputSymbolCheck_rep
#print axioms headGuard_exact
#print axioms inputIndex_exact
#print axioms walls_exact
#print axioms pickedBit_exact
#print axioms symbolTests_exact
#print axioms inputSymbolCheck_exact
end ATG.PaperII.PCMRecordInputSymbol
