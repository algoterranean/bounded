import PaperIIPCMDynamicPermitStages
import PaperIIPCMPermitAssembly

/-! Propagate the actual input ordinal through all native bounded
permit loops, using the same semantics as the verified fixed-r gates.
This is one ordinary native Boolean compiler for variable r. -/
namespace ATG.PaperII.PCMDynamicPermitFull
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordTapeStep PCMRecordHeadStep
open PCMRecordLengthOrder PCMPermitTableAlgebra PCMPermitNormalForm PCMPermitEventAlgebra PCMPermitStages
open PCMPermitAssembly PCMDynamicOrdinalAlgebra PCMDynamicEventSource PCMClockIndexed PCMRecordCompose
set_option maxHeartbeats 300000

theorem pastProgress_uniform:UWord pastProgress:=
  word_comp progressW (fun _=>left) progress_uniform (word_const _ PCMLeft.left_rep)

theorem nowProgress_uniform:UWord nowProgress:=
  word_comp progressW (fun _=>parentLeft) progress_uniform (word_const _ parentLeft_rep)

theorem priorRepack_uniform:UWord priorRepack :=by
  change WRep (packFields [liftW (fun _ w=>asBit (memberAt w)),liftW pastProgress,liftW nowProgress])
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact word_const _ (PCMBoolWordFull.boolWord _ memberAt_rep)
  · exact pastProgress_uniform
  · exact nowProgress_uniform

theorem priorLocal_uniform:UBool priorLocal:=
  disjunction _ _ (bool_const _ (lenLE_rep parentLeft left parentLeft_rep PCMLeft.left_rep))
    (bool_comp (fun _=>PCMPermitLocalGate.priorGate) priorRepack
      (bool_const _ PCMPermitLocalGate.priorGate_rep) priorRepack_uniform)

theorem priorAll_uniform:UBool priorAll:=
  all_uniform priorLocal (fun _=>left) (fun _=>id) priorLocal_uniform
    (word_const _ PCMLeft.left_rep) (word_const _ PCMIdentity.identity_rep)

theorem enum_uniform:UBool enumGate:=
  lenLE_uniform _ _ ordinal (word_const _ PCMLeft.left_rep)

theorem flagGate_uniform:UBool flagGate:=
  bool_comp flagW (fun _=>left) flag_uniform (word_const _ PCMLeft.left_rep)

theorem literal_uniform:UBool literalPermit:=
  conjunction _ _
    (conjunction _ _
      (conjunction _ _ enum_uniform (complement _ flagGate_uniform))
      (bool_const _ PCMIndexFull.boolAt_rep))
    priorAll_uniform

theorem permit_uniform:UBool permitKernel:=by
  have he:literalPermit=permitKernel:=by funext r w;exact literalPermit_exact r w
  rw [←he]
  exact literal_uniform

#print axioms pastProgress_uniform
#print axioms nowProgress_uniform
#print axioms priorRepack_uniform
#print axioms priorLocal_uniform
#print axioms priorAll_uniform
#print axioms enum_uniform
#print axioms flagGate_uniform
#print axioms literal_uniform
#print axioms permit_uniform
end ATG.PaperII.PCMDynamicPermitFull
