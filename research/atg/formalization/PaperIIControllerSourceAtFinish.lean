import PaperIIControllerSuppressNative
import PaperIIControllerSearchBuffer
import PaperIIPCMDescriptor
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
namespace ATG.PaperII.ControllerSourceAtFinish
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open PCMSourceNormalization PCMSearchTwin PCMEnum
open ControllerWordOps
open CanonicalClockNative (U)
open Loader ConePack
noncomputable section

/-- Exact action retraction on every actual legal scanned state, not
the false claim that decoded arbitrary out-of-range actions coincide. -/
theorem decode_act (P:PCMSearchTwin.Spec)(s a w v:Nat)(hs:s<P.q)(ha:a<4)(hw:w<3)(hv:v<3):
    (PCMSearchDecode.decode (PCMSearchTwin.code P) (PCMSearchTwin.code_legal P)).action s a w v=P.action s a w v:=by
  let j:=s*36+(a*9+w*3+v)
  have hj:j<P.q*36:=by dsimp [j];omega
  have h0:j/36=s:=by dsimp [j];omega
  have h1:j%36/9=a:=by dsimp [j];omega
  have h2:j%9/3=w:=by dsimp [j];omega
  have h3:j%3=v:=by dsimp [j];omega
  have hr:PCMSearchDecode.rawRow (PCMSearchTwin.code P) s a w v=PCMSearchTwin.row P s a w v:=by
    unfold PCMSearchDecode.rawRow PCMSearchTwin.code
    change ((List.range (P.q*36)).map (fun k=>PCMSearchTwin.row P (k/36) (k%36/9) (k%9/3) (k%3))).getD j _=_
    simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj,h0,h1,h2,h3]
  change PCMSearchDecode.act (PCMSearchTwin.code P) s a w v=P.action s a w v
  unfold PCMSearchDecode.act
  rw [hr]
  unfold PCMSearchTwin.row
  cases P.action s a w v
  rfl

theorem suppress_retract (P:PCMSearchTwin.Spec):
    PCMSearchTwin.code (PCMNormalizeSearch.suppress (PCMSearchDecode.decode (PCMSearchTwin.code P)
      (PCMSearchTwin.code_legal P)))=PCMSearchTwin.code (PCMNormalizeSearch.suppress P):=by
  change Code.mk P.q _=Code.mk P.q _
  apply congrArg (Code.mk P.q)
  apply List.map_congr_left
  intro j hj
  have h:j<P.q*36:=List.mem_range.mp hj
  have he:=decode_act P (j/36) (j%36/9) (j%9/3) (j%3) (by omega) (by omega) (by omega) (by omega)
  simp only [PCMSearchTwin.row,PCMNormalizeSearch.suppress,PCMNormalizeSearch.suppressAction]
  have hq:(PCMSearchDecode.decode (PCMSearchTwin.code P) (PCMSearchTwin.code_legal P)).q=P.q:=rfl
  simp only [he,hq]

theorem suppress_spec_exact (P:PCMSearchTwin.Spec):
    ControllerSuppressNative.serialize (markedCode .search (PCMSearchTwin.code P))=
       markedCode .search (PCMSearchTwin.code (PCMNormalizeSearch.suppress P)):=by
  rw [ControllerSuppressNative.serialize_exact _ (PCMSearchTwin.code_legal _),suppress_retract]

/-- The exact unsuppressed wrapper stage, comprising the actual timed
five-sector simulator, ordinary clock, and output draining wrapper. -/
def preSpec (C:Code)(hc:Legal .search C)(e:Nat):PCMSearchTwin.Spec:=
  PCMSearchWrapper.spec (PCMTwoClockWrapper.spec (PCMSearchBuffer.spec (PCMSearchDecode.decode C hc)) (e+1))
    (PCMTwoClockWrapper.swap (e+1))
def preInput (E:Word)(e:Nat):Word:=encode [E,U e]
def PreExact (f:Word→Word):Prop:=
  ∀ (E:Word)(C:Code)(e:Nat)(h:parseMarked .search E=some C),
    f (preInput E e)=markedCode .search (PCMSearchTwin.code (preSpec C (PCMSearchDecode.parsed_legal h) e))

def descriptorCode:WF:=nth 0
def descriptorDegree:WF:=PCMTraceDims.unaryOf (nth 1)
theorem descriptorDegree_rep:WRep descriptorDegree:=PCMTraceDims.unaryOf_rep _ (nth_rep _)
def wrapperInput:WF:=packFields [descriptorCode,descriptorDegree]
theorem wrapperInput_rep:WRep wrapperInput:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  exact nth_rep 0
  exact descriptorDegree_rep
def validSource:Word→Bool:=fun w=>(parseMarked .search (descriptorCode w)).isSome
theorem validSource_rep:BRep validSource:=PCMBooleanComp.boolComp (fun E=>(parseMarked .search E).isSome) descriptorCode (PCMCodeCap.parseFlag_rep PCMPermitTableFull.table .search) (nth_rep 0)

def chosen (f:WF):WF:=sel validSource
  (fun w=>ControllerSuppressNative.serialize (f (wrapperInput w)))
  (fun _=>markedCode .search SourceEnumeration.emptyRoutine.code)
theorem chosen_rep (f:WF)(hf:WRep f):WRep (chosen f):=
  sel_rep _ _ _ validSource_rep
    (wordComp ControllerSuppressNative.serialize (fun w=>f (wrapperInput w))
      ControllerSuppressNative.serialize_rep (wordComp f wrapperInput hf wrapperInput_rep))
    (ProducerBasic.const_rep _)

theorem chosen_exact (f:WF)(hf:PreExact f)(r:PCMEnum.Routine):
    chosen f (encodeRoutine r)=markedCode .search (sourceOf r).code:=by
  let w:=encodeRoutine r
  have h0:descriptorCode w=r.code:=nth_encode _ _ (by simp)
  have h1:nth 1 w=r.degreeWord:=nth_encode _ _ (by simp)
  have hD:descriptorDegree w=U r.degreeWord.length:=by simp [descriptorDegree,PCMTraceDims.unaryOf,h1,U]
  have hW:wrapperInput w=encode [r.code,U r.degreeWord.length]:=by
    unfold wrapperInput packFields
    simp only [List.map_cons,List.map_nil,h0,hD]
  have hV:validSource w=(parseMarked .search r.code).isSome:=by rw [validSource,h0]
  unfold sourceOf
  change chosen f w=_
  split
  · rename_i h
    simp only [chosen,sel,hV,h,Option.isSome_none,Bool.false_eq_true,if_false]
  · rename_i C h
    have hc:Legal .search C:=PCMSearchDecode.parsed_legal h
    have hInput:wrapperInput w=preInput r.code r.degreeWord.length:=hW
    simp only [chosen,sel,hV,h,Option.isSome_some,Bool.true_eq,if_true,hInput,hf _ _ _ h]
    exact suppress_spec_exact (preSpec C hc r.degreeWord.length)

def rawChosen (f:WF):WF:=fun w=>ControllerStripNative.serialize (chosen f w)
theorem rawChosen_rep (f:WF)(hf:WRep f):WRep (rawChosen f):=
  wordComp ControllerStripNative.serialize (chosen f) ControllerStripNative.serialize_rep (chosen_rep _ hf)
theorem rawChosen_exact (f:WF)(hf:PreExact f)(r:PCMEnum.Routine):
    rawChosen f (encodeRoutine r)=markedCode .search (rawSource r).code:=by
  rw [rawChosen,chosen_exact _ hf,ControllerStripNative.stripRoutine_code]
  rfl
def sourceCode (f:WF):WF:=fun w=>rawChosen f (PCMDescriptor.routineOf w)
theorem sourceCode_rep (f:WF)(hf:WRep f):WRep (sourceCode f):=
  wordComp (rawChosen f) PCMDescriptor.routineOf (rawChosen_rep _ hf) PCMDescriptor.routineOf_rep
theorem sourceCode_exact (f:WF)(hf:PreExact f)(j:Nat):
    sourceCode f (U j)=markedCode .search (sourceAt j).code:=by
  rw [sourceCode,PCMDescriptor.routineOf_exact]
  simpa [U,sourceAt] using rawChosen_exact f hf (routineAt j)

#print axioms decode_act
#print axioms suppress_retract
#print axioms suppress_spec_exact
#print axioms chosen_rep
#print axioms chosen_exact
#print axioms rawChosen_rep
#print axioms rawChosen_exact
#print axioms sourceCode_rep
#print axioms sourceCode_exact
end
end ATG.PaperII.ControllerSourceAtFinish
