import PaperIIPCMDynamicLaneCandidates
import PaperIIPCMDynamicOrdinalAlgebra

/-! Actual dynamic ordinal discovery and numeric answer selection.
The previous fixed-r event-source predicates now have a single
native representative for all ordinals via genuine parameterized
bounded table composition. -/
namespace ATG.PaperII.PCMDynamicEventSource
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordTapeStep
open PCMRecordLengthOrder PCMPermitTableAlgebra PCMPermitNormalForm PCMPermitEventAlgebra
open PCMEventDiscovery PCMEventAnswer PCMDynamicOrdinalAlgebra
set_option maxHeartbeats 1000000

theorem uniform_confl : UBool conflictCandidate:=PCMDynamicLaneCandidates.dynamicConflict
theorem uniform_num : UWord numericCandidate:=PCMDynamicLaneCandidates.dynamicNumeric

theorem conflictLocal_uniform:UBool conflictLocal:=
  bool_comp conflictCandidate (fun _=>conflictRepack) uniform_confl (word_const _ conflictRepack_rep)

theorem conflictScan_uniform:UBool conflictScan:=
  any_uniform conflictLocal (fun _=>conflictCap) (fun _=>conflictCtx)
    conflictLocal_uniform (word_const _ conflictCap_rep) (word_const _ conflictCtx_rep)

theorem discover_uniform:UBool discoverW:=by
  have he:conflictScan=discoverW:=by funext r w;exact conflictScan_exact r w
  rw [←he]
  exact conflictScan_uniform

theorem numLocal_uniform:UWord numLocal:=
  word_comp numericCandidate (fun _=>numRepack) uniform_num (word_const _ numRepack_rep)

theorem numPresent_uniform:UBool numPresent := by
  exact bool_comp (fun _=>eqConst [true]) _
    (bool_const _ (eqConst_rep [true]))
    (word_comp (fun _=>nth 0) numLocal (word_const _ (nth_rep 0)) numLocal_uniform)

theorem numIndex_uniform:UWord numIndex:=
  word_comp (fun _=>progressWord) _ (word_const _ progressWord_rep)
    (mask_uniform numPresent (fun _=>nth 1) (fun _=>id) numPresent_uniform
      (word_const _ (nth_rep 1)) (word_const _ PCMIdentity.identity_rep))

theorem selected_uniform:UWord selected:=
  word_comp numLocal _ numLocal_uniform (word_pair numIndex (fun _=>id) numIndex_uniform
    (word_const _ PCMIdentity.identity_rep))

theorem lenLE_uniform (f g:Nat→Word→Word)(hf:UWord f)(hg:UWord g):
    UBool (fun r w=>lenLE (f r) (g r) w):=
  lenLE_rep _ _ hf hg

theorem if_uniform (p:Nat→Word→Bool)(f g:Nat→Word→Word)
    (hp:UBool p)(hf:UWord f)(hg:UWord g):UWord (fun r w=>if p r w then f r w else g r w):=
  PCMConditionalWord.ifWord_rep _ _ _ hp hf hg

theorem answerScan_uniform:UWord answerScan:=
  if_uniform (fun r w=>lenLE (numIndex r) (nth 1) w) selected (fun _ _=>result none)
    (lenLE_uniform numIndex (fun _=>nth 1) numIndex_uniform (word_const _ (nth_rep 1)))
    selected_uniform (word_const _ (ProducerBasic.const_rep _))

theorem answer_uniform:UWord answerW:=by
  have he:answerScan=answerW:=by funext r w;exact answerScan_exact r w
  rw [←he]
  exact answerScan_uniform

#print axioms uniform_confl
#print axioms uniform_num
#print axioms conflictLocal_uniform
#print axioms conflictScan_uniform
#print axioms discover_uniform
#print axioms numLocal_uniform
#print axioms numPresent_uniform
#print axioms numIndex_uniform
#print axioms selected_uniform
#print axioms lenLE_uniform
#print axioms if_uniform
#print axioms answerScan_uniform
#print axioms answer_uniform
end ATG.PaperII.PCMDynamicEventSource
