import PaperIIPCMDynamicEventSource
import PaperIIPCMPermitAssembly

/-! Propagate the actual input ordinal through all native bounded
permit loops, using the same semantics as the verified fixed-r gates.
This is one ordinary native Boolean compiler for variable r. -/
namespace ATG.PaperII.PCMDynamicPermitFull
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordTapeStep PCMRecordHeadStep
open PCMRecordLengthOrder PCMPermitTableAlgebra PCMPermitNormalForm PCMPermitEventAlgebra PCMPermitStages
open PCMPermitAssembly PCMDynamicOrdinalAlgebra PCMDynamicEventSource PCMClockIndexed PCMRecordCompose
set_option maxHeartbeats 300000

theorem count_uniform':UWord countW:=
  count_uniform discoverW (fun _=>nth 1) (fun _=>id) discover_uniform
    (word_const _ (nth_rep 1)) (word_const _ PCMIdentity.identity_rep)

theorem answerFlag_uniform:UBool answerFlag:=
  bool_comp (fun _=>eqConst [true]) _ (bool_const _ (eqConst_rep [true]))
    (word_comp (fun _=>nth 0) answerW (word_const _ (nth_rep 0)) answer_uniform)

theorem rawBound_uniform:UWord rawBound:=
  word_comp (fun _=>nth 1) answerW (word_const _ (nth_rep 1)) answer_uniform

theorem hitCtx_uniform:UWord hitCtx:=by
  change WRep (packFields [liftW countW,liftW rawBound])
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · exact count_uniform'
  · exact rawBound_uniform

theorem invalidRow_uniform:UBool invalidRow:=
  conjunction answerFlag (fun r=>anyOf hitLocal (countW r) (hitCtx r)) answerFlag_uniform
    (any_uniform (fun _=>hitLocal) countW hitCtx (bool_const _ hitLocal_rep) count_uniform' hitCtx_uniform)

theorem unresolvedRow_uniform:UBool unresolvedRow:=
  conjunction (fun r w=> !eqConst [] (countW r w)) (fun r w=> !answerFlag r w)
    (complement (fun r w=>eqConst [] (countW r w)) (bool_comp (fun _=>eqConst []) countW (bool_const _ (eqConst_rep [])) count_uniform'))
    (complement answerFlag answerFlag_uniform)

#print axioms count_uniform'
#print axioms answerFlag_uniform
#print axioms rawBound_uniform
#print axioms hitCtx_uniform
#print axioms invalidRow_uniform
#print axioms unresolvedRow_uniform
end ATG.PaperII.PCMDynamicPermitFull
