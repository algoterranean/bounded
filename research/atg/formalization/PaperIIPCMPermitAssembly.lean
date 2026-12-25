import PaperIIPCMPermitStages

/-! Exact original permitKernel compilation reduced to concrete event
source (discover and answer) and one parameter-preserving table compiler.
This operates on arbitrary supplied membership-table bytes, including
malformed encodings and missing entries, with the original defaults. -/
namespace ATG.PaperII.PCMPermitAssembly
open PaperI.Native PCMKernelClosure PCMRecordFields ConePack PCMRecordLocal
open PCMClockIndexed PCMRecordLengthOrder
open PCMExecutable PCMPermitLocalGate PCMPermitNormalForm PCMPermitTableAlgebra PCMPermitEventAlgebra PCMPermitStages
set_option maxHeartbeats 1000000

def parentLeft (w:Word):Word:=left (right w)
def parentRight (w:Word):Word:=right (right w)
theorem parentLeft_rep:WRep parentLeft:=
  PCMWordCompFull.wordComp left right PCMLeft.left_rep PCMRight.right_rep
theorem parentRight_rep:WRep parentRight:=
  PCMWordCompFull.wordComp right right PCMRight.right_rep PCMRight.right_rep

def memberAt (w:Word):Bool:=PCMIndexFull.boolAt (pairRaw (left w) (parentRight w))
theorem memberAt_rep:BRep memberAt:=
  PCMBooleanComp.boolComp PCMIndexFull.boolAt _ PCMIndexFull.boolAt_rep
    (PCMPairFull.pair _ _ PCMLeft.left_rep parentRight_rep)

def suppliedMember (w:Word)(i:Nat):Bool:=(((decode (right w)).getD [])[i]?).getD [] == [true]

theorem memberAt_exact (w:Word)(i:Nat):
    memberAt (pairRaw (List.replicate i true) w)=suppliedMember w i:=by
  simp [memberAt,parentRight,PCMIndexFull.boolAt,PCMIndexFull.lookup,left_pair,right_pair,suppliedMember]

def pastProgress (r:Nat)(w:Word):Word:=progressW r (left w)
def nowProgress (r:Nat)(w:Word):Word:=progressW r (parentLeft w)

theorem pastProgress_rep (K:PTable)(r:Nat)(E:EventSource r):WRep (pastProgress r):=
  PCMWordCompFull.wordComp (progressW r) left (progressW_rep K r E) PCMLeft.left_rep
theorem nowProgress_rep (K:PTable)(r:Nat)(E:EventSource r):WRep (nowProgress r):=
  PCMWordCompFull.wordComp (progressW r) parentLeft (progressW_rep K r E) parentLeft_rep

def priorRepack (r:Nat)(w:Word):Word:=
  PCMClockIndexed.fields [fun w=>asBit (memberAt w),pastProgress r,nowProgress r] w

theorem priorRepack_rep (K:PTable)(r:Nat)(E:EventSource r):WRep (priorRepack r) :=by
  apply fields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact PCMBoolWordFull.boolWord _ memberAt_rep
  · exact pastProgress_rep K r E
  · exact nowProgress_rep K r E

def priorLocal (r:Nat)(w:Word):Bool:=
  lenLE parentLeft left w || priorGate (priorRepack r w)

theorem priorLocal_rep (K:PTable)(r:Nat)(E:EventSource r):BRep (priorLocal r):=
  PCMBooleanClosure.disjunction _ _
    (lenLE_rep parentLeft left parentLeft_rep PCMLeft.left_rep)
    (PCMBooleanComp.boolComp priorGate (priorRepack r) priorGate_rep (priorRepack_rep K r E))

theorem priorLocal_exact (r i:Nat)(w:Word):
    priorLocal r (pairRaw (List.replicate i true) w)=true ↔
      (left w ).length ≤ i ∨ suppliedMember w i = false ∨ progress r i < progress r (left w).length :=by
  have h:priorRepack r (pairRaw (List.replicate i true) w)=
      priorInput (suppliedMember w i) (progress r i) (progress r (left w).length):=by
    simp [priorRepack,PCMClockIndexed.fields,asBit,memberAt_exact,pastProgress,nowProgress,
      parentLeft,left_pair,right_pair,progressW_exact,priorInput]
  rw [priorLocal,Bool.or_eq_true,lenLE_exact,h,priorGate_exact]
  simp [parentLeft,left_pair,right_pair]

def priorAll (r:Nat):Word→Bool:=allOf (priorLocal r) left id
theorem priorAll_rep (K:PTable)(r:Nat)(E:EventSource r):BRep (priorAll r):=
  allOf_rep K _ _ _ (priorLocal_rep K r E) PCMLeft.left_rep PCMIdentity.identity_rep

theorem priorAll_exact (r:Nat)(w:Word):priorAll r w=true ↔
    ∀ i < (left w).length,suppliedMember w i = false ∨ progress r i < progress r (left w).length :=by
  rw [priorAll,allOf_exact]
  simp only [id_eq,priorLocal_exact]
  constructor
  · intro h i hi
    exact (h i (by omega)).resolve_left (by omega)
  · intro h i hi
    by_cases him : i < (left w).length
    · exact Or.inr (h i him)
    · exact Or.inl (by omega)

def enumGate (r:Nat)(w:Word):Bool:=lenLE (fun _=>List.replicate r true) left w
theorem enumGate_rep (r:Nat):BRep (enumGate r):=
  lenLE_rep _ _ (ProducerBasic.const_rep _) PCMLeft.left_rep

def flagGate (r:Nat)(w:Word):Bool:=flagW r (left w)
theorem flagGate_rep (K:PTable)(r:Nat)(E:EventSource r):BRep (flagGate r):=
  PCMBooleanComp.boolComp (flagW r) left (flagW_rep K r E) PCMLeft.left_rep

def literalPermit (r:Nat)(w:Word):Bool:=
  enumGate r w && !flagGate r w && PCMIndexFull.boolAt w && priorAll r w

theorem literalPermit_rep (K:PTable)(r:Nat)(E:EventSource r):BRep (literalPermit r):=
  PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _
      (PCMConjunctionFull.conjunction _ _ (enumGate_rep r)
        (PCMBooleanClosure.complement _ (flagGate_rep K r E))) PCMIndexFull.boolAt_rep)
    (priorAll_rep K r E)

theorem literalPermit_exact (r:Nat)(w:Word):
    literalPermit r w=permitKernel r w :=by
  apply Bool.eq_iff_iff.mpr
  simp only [literalPermit,Bool.and_eq_true,Bool.not_eq_true',enumGate,lenLE_exact,List.length_replicate,
    flagGate,flagW_exact,PCMIndexFull.boolAt,PCMIndexFull.lookup,priorAll_exact,suppliedMember]
  simp only [permitKernel,permit,Bool.and_eq_true,PCMLogOnePrefix.enum_exact,Bool.not_eq_true',
    List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq]

theorem permit_rep_of_events (K:PTable)(r:Nat)(E:EventSource r):BRep (permitKernel r):=by
  have hp:=literalPermit_rep K r E
  have he:literalPermit r=permitKernel r:=funext (literalPermit_exact r)
  rwa [he] at hp

#print axioms memberAt_rep
#print axioms memberAt_exact
#print axioms priorRepack_rep
#print axioms priorLocal_rep
#print axioms priorLocal_exact
#print axioms priorAll_rep
#print axioms priorAll_exact
#print axioms literalPermit_rep
#print axioms literalPermit_exact
#print axioms permit_rep_of_events
end ATG.PaperII.PCMPermitAssembly
