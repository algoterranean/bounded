import PaperIIPCMTraceStateAt
import PaperIIPCMParamTable
import PaperIIPCMFlagsExact
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMTraceFirstState
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordCompose
open PCMTraceDims PCMTraceStateAt PCMRecordHeadStep
open PCMParamFinishCore (paramTable)
open PCMTablesUnaryGrow (unary)

def probeInput : Word→Word :=
  packFields [fun w=>nth 0 (left w),fun w=>nth 1 (left w),fun w=>nth 2 (left w),fun w=>nth 3 (left w),right]
theorem probeInput_rep : WRep probeInput :=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact PCMWordCompFull.wordComp _ left (nth_rep 0) PCMLeft.left_rep
  · exact PCMWordCompFull.wordComp _ left (nth_rep 1) PCMLeft.left_rep
  · exact PCMWordCompFull.wordComp _ left (nth_rep 2) PCMLeft.left_rep
  · exact PCMWordCompFull.wordComp _ left (nth_rep 3) PCMLeft.left_rep
  · exact PCMRight.right_rep

def probeLive (k:Kind) (w:Word):Bool :=liveAt k (probeInput w)
theorem probeLive_rep (k:Kind):BRep (probeLive k):=
  PCMBooleanComp.boolComp (liveAt k) probeInput (liveAt_rep k) probeInput_rep

def boundInput (w:Word):Word:=pairRaw w (predWord (nth 2 w))
theorem boundInput_rep:WRep boundInput:=
  PCMPairFull.pair _ _ PCMIdentity.identity_rep (PCMWordCompFull.wordComp predWord (nth 2) predWord_rep (nth_rep 2))

def flags (k:Kind) (w:Word):Word :=paramTable (fun w=>asBit (probeLive k w)) (boundInput w)
theorem flags_rep (k:Kind):WRep (flags k):=by
  have h:=PCMBoolWordFull.boolWord _ (probeLive_rep k)
  exact PCMWordCompFull.wordComp (paramTable (fun w=>asBit (probeLive k w))) boundInput (PCMParamTable.table _ h) boundInput_rep

def allLive (k:Kind) (w:Word):Bool:=PCMFlagsFull.allTrue (flags k w)
theorem allLive_rep (k:Kind):BRep (allLive k):=
  PCMBooleanComp.boolComp PCMFlagsFull.allTrue (flags k) PCMFlagsFull.all_rep (flags_rep k)

def lastInput:Word→Word:=packFields [nth 0,nth 1,nth 2,nth 3,nth 2]
theorem lastInput_rep:WRep lastInput:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl <;> apply nth_rep

def firstTerminal (k:Kind) (acceptOnly:Bool) (w:Word):Bool:=
  !(nth 2 w==[]) && allLive k w && terminalAt k acceptOnly (lastInput w)
theorem firstTerminal_rep (k:Kind) (acceptOnly:Bool):BRep (firstTerminal k acceptOnly):=
  PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _
      (PCMBooleanClosure.complement _ (PCMBooleanComp.boolComp _ _ (eqConst_rep []) (nth_rep 2)))
      (allLive_rep k))
    (PCMBooleanComp.boolComp (terminalAt k acceptOnly) lastInput (terminalAt_rep k acceptOnly) lastInput_rep)

theorem input_fields (q:Nat) (F:Word) (T:Nat) (w:Word) (j:Nat):
    let d:=data q F T w j
    nth 0 d=List.replicate q true ∧ nth 1 d=F ∧ nth 2 d=List.replicate T true ∧ nth 3 d=w :=by
  exact ⟨nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp)⟩

theorem probe_exact (q:Nat) (F:Word) (T:Nat) (w:Word) (j i:Nat):
    probeInput (pairRaw (data q F T w j) (unary i))=data q F T w i:=by
  obtain ⟨h0,h1,h2,h3⟩:=input_fields q F T w j
  simp only [probeInput,packFields,List.map_cons,List.map_nil,left_pair,right_pair,h0,h1,h2,h3]
  all_goals rfl

theorem last_exact (q:Nat) (F:Word) (T:Nat) (w:Word) (j:Nat):
    lastInput (data q F T w j)=data q F T w T:=by
  obtain ⟨h0,h1,h2,h3⟩:=input_fields q F T w j
  simp only [lastInput,packFields,List.map_cons,List.map_nil,h0,h1,h2,h3]
  all_goals rfl

theorem flags_exact (k:Kind) (q:Nat) (F:Word) (T:Nat) (w:Word) (j:Nat) (hT:0<T):
    flags k (data q F T w j)=ConePack.encode ((List.range T).map (fun i=>asBit (liveAt k (data q F T w i)))):=by
  obtain ⟨h0,h1,h2,h3⟩:=input_fields q F T w j
  unfold flags paramTable boundInput
  rw [left_pair,right_pair,h2,predWord_unary,List.length_replicate,Nat.sub_add_cancel (by omega)]
  simp [probeLive,probe_exact]

theorem allLive_exact (k:Kind) (q:Nat) (F:Word) (T:Nat) (w:Word) (j:Nat) (hT:0<T):
    allLive k (data q F T w j)=true ↔ ∀ i<T,liveAt k (data q F T w i)=true:=by
  rw [allLive,flags_exact k q F T w j hT,PCMFlagsExact.all_encoded]
  constructor
  · intro h i hi
    have hm:asBit (liveAt k (data q F T w i))∈
        (List.range T).map (fun i=>asBit (liveAt k (data q F T w i))):=List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    simpa [asBit] using h _ hm
  · intro h a hm
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hm
    simp [asBit,h i (List.mem_range.mp hi)]

/-- Complete native first-state and earlier-live traversal of the
original supplied packed trace rows. On successful literal packed
decoding this matches exactly the earlier-live and terminal/accept
state predicates on the actual supplied one-hot states. Adjacent
transition validity is a separate predicate of the same trace. -/
theorem firstTerminal_exact (k:Kind) (acceptOnly:Bool) (q:Nat) (F:Word) (T:Nat) (w:Word) (j:Nat)
    (R:List Word) (Z:List WireRow) (h:unpackTrace k q F.length T w=some (R,Z)):
    firstTerminal k acceptOnly (data q F T w j)=true ↔
      0<T ∧
      (∀ i<T,∃ s,decodeHot (q+2) (Z.getD i (encodeWire k q F.length T (initial k none T))).state=some s ∧ s<q) ∧
      ∃ s,decodeHot (q+2) (Z.getD T (encodeWire k q F.length T (initial k none T))).state=some s ∧
        (s=q ∨ acceptOnly=false ∧ s=q+1) :=by
  obtain ⟨_,_,h2,_⟩:=input_fields q F T w j
  unfold firstTerminal
  rw [h2,last_exact]
  by_cases ht:0<T
  · have hnil:List.replicate T true≠[]:=by
      intro he
      have hlen:=congrArg List.length he
      simp at hlen
      omega
    have hbeq:(List.replicate T true==[])=false:=beq_eq_false_iff_ne.mpr hnil
    simp only [Bool.and_eq_true,Bool.not_eq_true',hbeq,true_and,ht]
    rw [allLive_exact k q F T w j ht,terminal_exact k acceptOnly q F T T w R Z h (by omega)]
    constructor
    · rintro ⟨hl,hend⟩
      exact ⟨fun i hi=>(live_exact k q F T i w R Z h (by omega)).mp (hl i hi),hend⟩
    · rintro ⟨hl,hend⟩
      exact ⟨fun i hi=>(live_exact k q F T i w R Z h (by omega)).mpr (hl i hi),hend⟩
  · have he:T=0:=by omega
    simp [he]

#print axioms firstTerminal_rep
#print axioms flags_exact
#print axioms firstTerminal_exact
end ATG.PaperII.PCMTraceFirstState
