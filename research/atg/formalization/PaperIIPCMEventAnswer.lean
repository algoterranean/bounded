import PaperIIPCMEventDiscovery
import PaperIIPCMPermitStages
import PaperIIPCMConditionalWord

/-! Scan the genuine candidate words through ordinal s, retain the first
numeric answer if present and leave the result in its raw ordinal coding.
The only local premise is a single-candidate numeric output program. -/
namespace ATG.PaperII.PCMEventAnswer
open PaperI.Native PCMKernelClosure PCMRecordFields ConePack PCMClockIndexed
open PCMExecutable PCMLiteralLearner PCMFiniteLog PCMEnum PCMRecordLocal PCMRecordLengthOrder
open PCMPermitTableAlgebra PCMPermitEventAlgebra PCMPermitNormalForm PCMEventDiscovery PCMLogOnePrefix
set_option maxHeartbeats 1000000

def result (a:Option Nat):Word:=match a with
  | none=>encode [[false],[]]
  | some B=>encode [[true],wordAt B]

def numericOption (r j:Nat)(w:Word):Option Nat:=(eventAt w).findSome? (readNumeric r j)
def numericCandidate (r:Nat)(w:Word):Word:=result (numericOption r (nth 0 w).length (nth 1 w))

theorem numeric_mem (r j:Nat)(w:Word)(B:Nat):
    numericOption r j w=some B ↔ Event.numeric r j B∈eventAt w :=by
  constructor
  · intro h
    obtain ⟨xs,e,ys,he,hr,_⟩:=List.findSome?_eq_some_iff.mp h
    rw [readNumeric_exact hr] at he
    rw [he]
    simp
  · intro hm
    cases h:numericOption r j w with
    | none=>
      have hh:=List.findSome?_eq_none_iff.mp h _ hm
      simp [readNumeric] at hh
    | some b=>
      have he:Event.numeric r j b∈eventAt w:=by
        obtain ⟨xs,e,ys,he,hr,_⟩:=List.findSome?_eq_some_iff.mp h
        rw [readNumeric_exact hr] at he
        rw [he]
        simp
      have hB:=eventAt_numeric_sound hm
      have hb:=eventAt_numeric_sound he
      rw [hB] at hb
      exact congrArg some ((Option.some.inj hb).symm)

theorem answer_at_iff (r j s B:Nat):
    answer r j s=some B ↔ ∃ t≤s,numericOption r j (wordAt t)=some B :=by
  rw [answered_mem]
  unfold logAt
  simp only [List.mem_flatMap,List.mem_range,round,List.mem_cons]
  constructor
  · rintro ⟨i,hi,h|h⟩
    · contradiction
    · exact ⟨i,by omega,(numeric_mem _ _ _ _).mpr h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨i,by omega,Or.inr ((numeric_mem _ _ _ _).mp h)⟩

def numRepack (w:Word):Word:=PCMClockIndexed.fields [fun w=>nth 0 (right w),roundWord] w
theorem numRepack_rep:WRep numRepack:=by
  apply fields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · exact PCMWordCompFull.wordComp (nth 0) right (nth_rep 0) PCMRight.right_rep
  · exact roundWord_rep

def numLocal (r:Nat)(w:Word):Word:=numericCandidate r (numRepack w)
theorem numLocal_rep (r:Nat)(h:WRep (numericCandidate r)):WRep (numLocal r):=
  PCMWordCompFull.wordComp (numericCandidate r) numRepack h numRepack_rep

theorem numLocal_exact (r i:Nat)(w:Word):
    numLocal r (pairRaw (List.replicate i true) w)=result (numericOption r (nth 0 w).length (wordAt i)) :=by
  have h0:nth 0 (encode [nth 0 w,wordAt i])=nth 0 w:=nth_encode _ _ (by simp)
  have h1:nth 1 (encode [nth 0 w,wordAt i])=wordAt i:=nth_encode _ _ (by simp)
  simp [numLocal,numericCandidate,numRepack,PCMClockIndexed.fields,left_pair,right_pair,roundWord,h0,h1]

def numPresent (r:Nat)(w:Word):Bool:=eqConst [true] (nth 0 (numLocal r w))
theorem numPresent_rep (r:Nat)(h:WRep (numericCandidate r)):BRep (numPresent r):=
  PCMBooleanComp.boolComp (eqConst [true]) _ (eqConst_rep [true])
    (PCMWordCompFull.wordComp (nth 0) (numLocal r) (nth_rep 0) (numLocal_rep r h))

theorem numPresent_exact (r i:Nat)(w:Word):numPresent r (pairRaw (List.replicate i true) w)=
    (numericOption r (nth 0 w).length (wordAt i)).isSome :=by
  rw [numPresent,numLocal_exact]
  cases h:numericOption r (nth 0 w).length (wordAt i) with
  | none=>rw [result,show nth 0 (encode [[false],[]])=[false] from nth_encode _ _ (by simp)];rfl
  | some B=>rw [result,show nth 0 (encode [[true],wordAt B])=[true] from nth_encode _ _ (by simp)];rfl

def numIndex (r:Nat)(w:Word):Word:=
  progressWord (maskOf (numPresent r) (nth 1) id w)
theorem numIndex_rep (K:PTable)(r:Nat)(h:WRep (numericCandidate r)):WRep (numIndex r):=
  PCMWordCompFull.wordComp progressWord (maskOf (numPresent r) (nth 1) id)
    progressWord_rep (maskOf_rep K _ _ _ (numPresent_rep r h) (nth_rep 1) PCMIdentity.identity_rep)

def numMask (r:Nat)(w:Word):Word :=
  mask (fun i=>(numericOption r (nth 0 w).length (wordAt i)).isSome) ((nth 1 w).length+1)

theorem numIndex_exact (r:Nat)(w:Word):numIndex r w=List.replicate ((numMask r w).findIdx id) true:=by
  rw [numIndex,maskOf_exact]
  simp [progressWord,numMask,mask,numPresent_exact]

def selected (r:Nat)(w:Word):Word:=numLocal r (pairRaw (numIndex r w) w)
theorem selected_rep (K:PTable)(r:Nat)(h:WRep (numericCandidate r)):WRep (selected r):=
  PCMWordCompFull.wordComp (numLocal r) _ (numLocal_rep r h)
    (PCMPairFull.pair _ _ (numIndex_rep K r h) PCMIdentity.identity_rep)

def answerScan (r:Nat)(w:Word):Word:=
  if lenLE (numIndex r) (nth 1) w then selected r w else result none

theorem answerScan_rep (K:PTable)(r:Nat)(h:WRep (numericCandidate r)):WRep (answerScan r):=
  PCMConditionalWord.ifWord_rep _ _ _
    (lenLE_rep _ _ (numIndex_rep K r h) (nth_rep 1))
    (selected_rep K r h) (ProducerBasic.const_rep _)

theorem answerScan_exact (r:Nat)(w:Word):answerScan r w=answerW r w:=by
  let j:=(nth 0 w).length
  let s:=(nth 1 w).length
  let M:=numMask r w
  let k:=M.findIdx id
  have hm:M.length=s+1:=by simp [M,numMask,mask_length,s]
  have hk:k≤s+1:=by have he:=@List.findIdx_le_length Bool id M;simpa only [hm,k] using he
  have he:lenLE (numIndex r) (nth 1) w=true ↔ k≤s:=by
    rw [lenLE_exact,numIndex_exact,List.length_replicate]
  by_cases hs:k≤s
  · have hflag:lenLE (numIndex r) (nth 1) w=true:=he.mpr hs
    have hidx:k<M.length:=by omega
    have hf:=@List.findIdx_getElem Bool id M hidx
    have hv:(numericOption r j (wordAt k)).isSome=true:=by
      simpa [M,numMask,mask_get,j,k] using hf
    cases h:numericOption r j (wordAt k) with
    | none=>simp [h] at hv
    | some B=>
      have hA:answer r j s=some B:=(answer_at_iff _ _ _ _).mpr ⟨k,hs,h⟩
      rw [answerScan,if_pos hflag,selected,numIndex_exact,numLocal_exact]
      change result (numericOption r j (wordAt k))=answerW r w
      rw [h]
      unfold answerW
      change result (some B)=(match answer r j s with
        | none=>encode [[false],[]]
        | some B=>encode [[true],wordAt B])
      rw [hA]
      rfl
  · have hflag:lenLE (numIndex r) (nth 1) w=false:=by
      cases ht:lenLE (numIndex r) (nth 1) w with
      | false=>rfl
      | true=>exact False.elim (hs (he.mp ht))
    have hA:answer r j s=none:=by
      cases h:answer r j s with
      | none=>rfl
      | some B=>
        obtain ⟨t,ht,hT⟩:=(answer_at_iff _ _ _ _).mp h
        have hlt:t<k:=by omega
        have hf:=@List.not_of_lt_findIdx Bool id M t hlt
        have hv:(numericOption r j (wordAt t)).isSome=false:=by
          simpa [M,numMask,mask_get,j] using hf
        simp [hT] at hv
    rw [answerScan,if_neg (by simp [hflag])]
    unfold answerW
    change result none=(match answer r j s with
      | none=>encode [[false],[]]
      | some B=>encode [[true],wordAt B])
    rw [hA]
    rfl

theorem answer_rep_of_candidate (K:PTable)(r:Nat)(h:WRep (numericCandidate r)):
    WRep (answerW r):=by
  have hp:=answerScan_rep K r h
  rwa [show answerScan r=answerW r from funext (answerScan_exact r)] at hp

#print axioms numeric_mem
#print axioms answer_at_iff
#print axioms numRepack_rep
#print axioms numLocal_exact
#print axioms numPresent_exact
#print axioms numIndex_exact
#print axioms answerScan_rep
#print axioms answerScan_exact
#print axioms answer_rep_of_candidate
end ATG.PaperII.PCMEventAnswer
