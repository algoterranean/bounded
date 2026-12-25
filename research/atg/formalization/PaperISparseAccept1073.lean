import PaperIIControllerPreCompose1068
import PaperISparseLiftSerialize1073
import PaperIIDynamicConfigIndexFull

namespace PaperI.SparseAccept1073
open PaperI.Native SparseEnumeration1072 SparseSearchLift1073 SparseLiftSerialize1073
open ATG.PaperII PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open PCMCodeShape ConePack Loader ControllerWordOps PCMRecordLocal PCMRecordLengthOrder
open CanonicalClockNative (U)
open DynamicTraceAssembly PCMWireFields CanonicalRecords
noncomputable section
set_option maxHeartbeats 1000000

def input (E F:PaperI.Native.Bits)(t:Nat):Word:=encode [mark E,F,U t]
def liftInput:WF:=fun w=>serialize (nth 0 w)
theorem liftInput_rep:WRep liftInput:=wordComp serialize _ serialize_rep (nth_rep _)
def query:WF:=packFields [liftInput,nth 1,nth 2,nth 2]
theorem query_rep:WRep query:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact liftInput_rep
  · exact nth_rep _
  · exact nth_rep _
  · exact nth_rep _

def state (f:WF):WF:=fun w=>nth 0 (f (query w))
theorem state_rep (f:WF)(hf:WRep f):WRep (state f):=wordComp (nth 0) _ (nth_rep _) (wordComp f query hf query_rep)
def stateIndex (f:WF):WF:=fun w=>U ((state f w).findIdx id)
theorem stateIndex_rep (f:WF)(hf:WRep f):WRep (stateIndex f):=wordComp (fun w=>U (w.findIdx id)) (state f) PCMRecordHot.hotIndex_rep (state_rep f hf)
def sourceQ : WF:=fun w=>qWord (nth 0 w)
theorem sourceQ_rep:WRep sourceQ:=wordComp qWord _ qWord_rep (nth_rep _)
def valid (w:Word):Bool:=PCMCodeParse.valid .search (nth 0 w)
theorem valid_rep:BRep valid:=PCMBooleanComp.boolComp (PCMCodeParse.valid .search) (nth 0) (PCMCodeCap.valid_rep PCMPermitTableFull.table _) (nth_rep _)
def accept (f:WF)(w:Word):Bool:=valid w && eq (stateIndex f) sourceQ w
theorem accept_rep (f:WF)(hf:WRep f):BRep (accept f):=PCMConjunctionFull.conjunction _ _ valid_rep
  (eq_rep _ _ (stateIndex_rep f hf) sourceQ_rep)

theorem fields_exact (E F:PaperI.Native.Bits)(t:Nat):
    nth 0 (input E F t)=mark E ∧ nth 1 (input E F t)=F ∧ nth 2 (input E F t)=U t :=
  ⟨nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp)⟩

theorem accept_exact (f:WF)(hf:ActualRowAt f)(E F:PaperI.Native.Bits)(t:Nat):
    accept f (input E F t)=yes E F t :=by
  obtain ⟨he,hF,ht⟩:=fields_exact E F t
  have hv:valid (input E F t)=(machine E).isSome:=by rw [valid,he,PCMCodeCap.parseFlag_eq];rfl
  cases hp:machine E with
  | none=>
    rw [accept,hv,hp]
    have he' : ∀ (c:Config) (k:Nat),ATG.PaperII.FairProducer.iterate (step .search none F) c k=c := by
      intro c k;induction k with
      | zero=>rfl
      | succ k ih=>rw [ATG.PaperII.FairProducer.iterate,ih];rfl
    simp [yes,result,hp,codeQ,he',initial]
  | some C=>
    have hp':parseMarked .search (mark E)=some C:=hp
    have hc:Legal .search C:=PCMSearchDecode.parsed_legal hp'
    have he':mark E=markedCode .search C:=ControllerPreCompose1068.parsed_exact _ _ _ hp'
    have hq:sourceQ (input E F t)=U C.q:=by rw [sourceQ,he,he',qSearch_exact _ hc]
    have hquery:query (input E F t)=atQuery (liftCode C) F t t:=by
      unfold query packFields liftInput
      simp only [List.map_cons,List.map_nil,he,hF,ht,he',serialize_exact_lift _ hc]
      rfl
    have hstate:state f (input E F t)=oneHot (C.q+2) (result E F t).state:=by
      rw [state,hquery,hf _ _ _ _ (liftCode_legal _ hc) (by omega)]
      rw [show actualRow (liftCode C) F t t=liftCfg t (result E F t) from by
        unfold actualRow result
        rw [hp,iterate_exact _ _ _ _ hc]]
      unfold physicalFields encodeWire
      rw [nth_encode _ _ (by simp)]
      rfl
    have hi:(result E F t).state<C.q+2:=by
      have h:=ATG.PaperII.FairProducer.iterate_inv .search C F t t (Loader.serialize_exact _ _ hc)
      unfold result;rw [hp]
      have h':=(h.1)
      change _≤C.q+1 at h'
      omega
    rw [accept,hv,hp]
    apply Bool.eq_iff_iff.mpr
    simp only [Option.isSome_some,Bool.true_and]
    rw [eq,PCMRecordHeadStep.eqW_exact]
    unfold stateIndex
    rw [hstate,oneHot_findIdx hi,hq]
    unfold yes
    simp [hp,U,codeQ]

theorem native_accept:∃ g:Word→Bool,BRep g ∧ ∀ E F t,g (input E F t)=yes E F t :=by
  obtain ⟨f,hf,h⟩:=DynamicConfigIndexFull.actualRowAt_native
  exact ⟨accept f,accept_rep _ hf,accept_exact _ h⟩

#print axioms accept_rep
#print axioms accept_exact
#print axioms native_accept
end
end PaperI.SparseAccept1073
