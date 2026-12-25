import PaperIIPCMTracePackedSlices
import PaperIIPCMClockLocalRecurrence
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMTraceStateAt
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordHeadStep PCMRecordLengthOrder PCMRecordSlices PCMRecordHot PCMTraceDims

def stateField (k:Kind) : Word→Word :=takeBy qPlus (rowRaw k)
theorem stateField_rep (k:Kind):WRep (stateField k) :=
  takeBy_rep _ _ qPlus_rep (rowRaw_rep k)

def stateValue (k:Kind) (w:Word):Word:=List.replicate ((stateField k w).findIdx id) true
theorem stateValue_rep (k:Kind):WRep (stateValue k):=
  PCMWordCompFull.wordComp (fun w=>List.replicate (w.findIdx id) true) (stateField k) hotIndex_rep (stateField_rep k)

def stateOK (k:Kind) (w:Word):Bool :=hotField (pairRaw (qPlus w) (stateField k w))
theorem stateOK_rep (k:Kind):BRep (stateOK k):=
  PCMBooleanComp.boolComp hotField (fun w=>pairRaw (qPlus w) (stateField k w)) hotField_rep (PCMPairFull.pair qPlus (stateField k) qPlus_rep (stateField_rep k))

def stateNext (k:Kind) (w:Word):Word:=stateValue k w++[true]
theorem stateNext_rep (k:Kind):WRep (stateNext k):=
  ProducerClockFields.append_rep _ _ (stateValue_rep k) (ProducerBasic.const_rep [true])

def qWord : Word→Word :=unaryOf (nth 0)
theorem qWord_rep : WRep qWord:=unaryOf_rep _ (nth_rep 0)
def qNext (w:Word):Word:=qWord w++[true]
theorem qNext_rep:WRep qNext:=ProducerClockFields.append_rep _ _ qWord_rep (ProducerBasic.const_rep [true])

def liveAt (k:Kind) (w:Word):Bool:=stateOK k w && lenLE (stateNext k) qWord w
theorem liveAt_rep (k:Kind):BRep (liveAt k):=
  PCMConjunctionFull.conjunction _ _ (stateOK_rep k) (lenLE_rep _ _ (stateNext_rep k) qWord_rep)

def terminalAt (k:Kind) (acceptOnly:Bool) (w:Word):Bool:=
  stateOK k w && (eqW (stateValue k) qWord w || (!acceptOnly && eqW (stateValue k) qNext w))
theorem terminalAt_rep (k:Kind) (acceptOnly:Bool):BRep (terminalAt k acceptOnly):=by
  have hA:=eqW_rep _ _ (stateValue_rep k) qWord_rep
  have hB:=eqW_rep _ _ (stateValue_rep k) qNext_rep
  cases acceptOnly
  · exact PCMConjunctionFull.conjunction _ _ (stateOK_rep k) (PCMBooleanClosure.disjunction _ _ hA hB)
  · have he:terminalAt k true=(fun w=>stateOK k w && eqW (stateValue k) qWord w):=by
      funext w
      simp only [terminalAt,Bool.not_true,Bool.false_and,Bool.or_false]
    rw [he]
    exact PCMConjunctionFull.conjunction _ _ (stateOK_rep k) hA

theorem state_codec (k:Kind) (q n T:Nat) (z:WireRow)
    (hg:(wireCodec k q n T).good z) :
    ((wireCodec k q n T).encode z).take (q+2)=z.state :=by
  have hlen:=((wireCodec_good k q n T z).mp hg).1
  change (z.state++_).take (q+2)=z.state
  rw [←hlen]
  simp

theorem actualState (k:Kind) (q:Nat) (F:Word) (T i:Nat) (w:Word) (R:List Word) (Z:List WireRow)
    (h:unpackTrace k q F.length T w=some (R,Z)) (hi:i≤T):
    stateField k (data q F T w i)=(Z.getD i (encodeWire k q F.length T (initial k none T))).state :=by
  let d:=data q F T w i
  let z:=Z.getD i (encodeWire k q F.length T (initial k none T))
  have hr:=unpacked_slices k q F T i w R Z h hi
  obtain ⟨hg,_⟩:=unpackTrace_exact.mp h
  have hz:Z.length=T+1:=((listCodec_good _ _ _).mp hg.2).1
  have hzmem:z∈Z:=PaperI.Native.getD_mem (xs:=Z) (i:=i) (by omega)
  have hzg:(wireCodec k q F.length T).good z:=((listCodec_good _ _ _).mp hg.2).2 z hzmem
  have hlen:(qPlus d).length=q+2:=by
    have hq:nth 0 d=List.replicate q true:=nth_encode _ _ (by simp)
    simp [qPlus,hq]
  have hraw:rowRaw k d=(wireCodec k q F.length T).encode z:=hr.2
  change stateField k d=z.state
  rw [stateField,takeBy_exact _ _ _ (by rw [hlen,hraw,(wireCodec k q F.length T).encode_size _ hzg,wireCodec_size];omega),
    hlen,hraw,state_codec k q F.length T z hzg]

theorem fields_exact (k:Kind) (q:Nat) (F:Word) (T i:Nat) (w:Word) (R:List Word) (Z:List WireRow)
    (h:unpackTrace k q F.length T w=some (R,Z)) (hi:i≤T) :
    let d:=data q F T w i
    let s:=(Z.getD i (encodeWire k q F.length T (initial k none T))).state
    stateOK k d=(decodeHot (q+2) s).isSome ∧
    stateValue k d=List.replicate (s.findIdx id) true ∧
    qWord d=List.replicate q true :=by
  dsimp only
  let d:=data q F T w i
  let s:=(Z.getD i (encodeWire k q F.length T (initial k none T))).state
  have hq:nth 0 d=List.replicate q true:=nth_encode _ _ (by simp)
  have hlen:(qPlus d).length=q+2:=by simp [qPlus,hq]
  have hs:stateField k d=s:=actualState k q F T i w R Z h hi
  refine ⟨?_,?_,?_⟩
  · rw [stateOK,hotField_exact,hlen,hs]
  · change stateValue k d=List.replicate (s.findIdx id) true
    rw [stateValue,hs]
  · change qWord d=List.replicate q true
    simp only [qWord,unaryOf,hq,List.length_replicate]

theorem live_exact (k:Kind) (q:Nat) (F:Word) (T i:Nat) (w:Word) (R:List Word) (Z:List WireRow)
    (h:unpackTrace k q F.length T w=some (R,Z)) (hi:i≤T) :
    liveAt k (data q F T w i)=true ↔
      ∃ s,decodeHot (q+2) (Z.getD i (encodeWire k q F.length T (initial k none T))).state=some s ∧ s<q :=by
  obtain ⟨hOK,hVal,hq⟩:=fields_exact k q F T i w R Z h hi
  let z:=(Z.getD i (encodeWire k q F.length T (initial k none T))).state
  unfold liveAt
  rw [Bool.and_eq_true,hOK,lenLE_exact,hq,stateNext,hVal]
  change (decodeHot (q+2) z).isSome=true ∧ (List.replicate (z.findIdx id) true++[true]).length≤
    (List.replicate q true).length ↔ _
  constructor
  · rintro ⟨hs,hlt⟩
    obtain ⟨s,hS⟩:=Option.isSome_iff_exists.mp hs
    have he:=PCMClockLocalRecurrence.hotVal_exact hS
    simp [he] at hlt
    exact ⟨s,hS,by omega⟩
  · rintro ⟨s,hS,hs⟩
    have he:=PCMClockLocalRecurrence.hotVal_exact hS
    change z.findIdx id=s at he
    change decodeHot (q+2) z=some s at hS
    rw [hS,he]
    simp
    omega

theorem terminal_exact (k:Kind) (acceptOnly:Bool) (q:Nat) (F:Word) (T i:Nat) (w:Word) (R:List Word) (Z:List WireRow)
    (h:unpackTrace k q F.length T w=some (R,Z)) (hi:i≤T) :
    terminalAt k acceptOnly (data q F T w i)=true ↔
      ∃ s,decodeHot (q+2) (Z.getD i (encodeWire k q F.length T (initial k none T))).state=some s ∧
        (s=q ∨ acceptOnly=false ∧ s=q+1) :=by
  obtain ⟨hOK,hVal,hq⟩:=fields_exact k q F T i w R Z h hi
  let z:=(Z.getD i (encodeWire k q F.length T (initial k none T))).state
  unfold terminalAt
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  rw [hOK,eqW_exact,eqW_exact,hVal,hq,qNext,hq]
  change (decodeHot (q+2) z).isSome=true ∧
    (List.replicate (z.findIdx id) true=List.replicate q true ∨
      acceptOnly=false ∧ List.replicate (z.findIdx id) true=List.replicate q true++[true]) ↔ _
  constructor
  · rintro ⟨hS,hs⟩
    obtain ⟨s,he⟩:=Option.isSome_iff_exists.mp hS
    have hfind:=PCMClockLocalRecurrence.hotVal_exact he
    refine ⟨s,he,?_⟩
    rcases hs with hs|⟨ha,hs⟩
    · left;simpa [hfind] using congrArg List.length hs
    · right;exact ⟨ha,by simpa [hfind] using congrArg List.length hs⟩
  · rintro ⟨s,he,hs⟩
    have hfind:=PCMClockLocalRecurrence.hotVal_exact he
    change z.findIdx id=s at hfind
    change decodeHot (q+2) z=some s at he
    refine ⟨by rw [he];rfl,?_⟩
    rcases hs with hs|⟨ha,hs⟩
    · left;simp [hfind,hs]
    · right;exact ⟨ha,by rw [hfind,hs,List.replicate_add];rfl⟩

#print axioms actualState
#print axioms liveAt_rep
#print axioms terminalAt_rep
#print axioms live_exact
#print axioms terminal_exact
end ATG.PaperII.PCMTraceStateAt
