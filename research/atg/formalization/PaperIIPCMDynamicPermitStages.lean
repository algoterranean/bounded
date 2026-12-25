import PaperIIPCMDynamicPermitRows
import PaperIIPCMPermitAssembly

/-! Propagate the actual input ordinal through all native bounded
permit loops, using the same semantics as the verified fixed-r gates.
This is one ordinary native Boolean compiler for variable r. -/
namespace ATG.PaperII.PCMDynamicPermitFull
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordTapeStep PCMRecordHeadStep
open PCMRecordLengthOrder PCMPermitTableAlgebra PCMPermitNormalForm PCMPermitEventAlgebra PCMPermitStages
open PCMPermitAssembly PCMDynamicOrdinalAlgebra PCMDynamicEventSource PCMClockIndexed PCMRecordCompose
set_option maxHeartbeats 300000

theorem invalidLocal_uniform:UBool invalidLocal:=
  bool_comp invalidRow (fun _=>rowRepack) invalidRow_uniform (word_const _ rowRepack_rep)

theorem invalidAt_uniform:UBool invalidAtW:=
  any_uniform invalidLocal (fun _=>id) (fun _=>id) invalidLocal_uniform
    (word_const _ PCMIdentity.identity_rep) (word_const _ PCMIdentity.identity_rep)

theorem flagLocal_uniform:UBool flagLocal:=
  bool_comp invalidAtW (fun _=>left) invalidAt_uniform (word_const _ PCMLeft.left_rep)

theorem flag_uniform:UBool flagW:=
  any_uniform flagLocal (fun _=>id) (fun _=>id) flagLocal_uniform
    (word_const _ PCMIdentity.identity_rep) (word_const _ PCMIdentity.identity_rep)

theorem unresolvedLocal_uniform:UBool unresolvedLocal:=
  disjunction _ _
    (bool_const _ (lenLE_rep right left PCMRight.right_rep PCMLeft.left_rep))
    (bool_comp unresolvedRow (fun _=>rowRepack) unresolvedRow_uniform (word_const _ rowRepack_rep))

theorem progress_uniform:UWord progressW:=
  word_comp (fun _=>progressWord) _ (word_const _ progressWord_rep)
    (mask_uniform unresolvedLocal (fun _=>id) (fun _=>id) unresolvedLocal_uniform
      (word_const _ PCMIdentity.identity_rep) (word_const _ PCMIdentity.identity_rep))

#print axioms invalidLocal_uniform
#print axioms invalidAt_uniform
#print axioms flagLocal_uniform
#print axioms flag_uniform
#print axioms unresolvedLocal_uniform
#print axioms progress_uniform
end ATG.PaperII.PCMDynamicPermitFull
