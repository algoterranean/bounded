import PaperIIIInterpreterInput
import PaperIIIInterpreterGrant

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIICNBarePadding ATGPaperIIICNBareTotal ATGPaperIIICNBareLaws
open ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIIGenericScanHost
open ATGPaperIIIGenericScanGrant
open ATGPaperIIINativeCeiling ATGPaperIIINativeStaticChecker
open ATGPaperIIIInterpreterCode ATGPaperIIIInterpreterGrant
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIINativeOnly
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

theorem full_scale_guard (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (r : M.Num) :
    ∃ hr hx,Eval M (guardEnv r (suc M r) hr hx) s (pureGuard cnExp 1 1) := by
  let F:=basic_facts M HV s
  let L:=cn_graphLaws M HV s
  obtain ⟨hr,_,Hr⟩:=bracket_total F HV s cnExp L r
  obtain ⟨hx,_,Hx⟩:=bracket_total F HV s cnExp L (suc M r)
  obtain ⟨Z,hZ⟩:=bracket_build F HV s cnExp L r hr Hr
  obtain ⟨W,hW⟩:=bracket_build F HV s cnExp L (suc M r) hx Hx
  have hrx:=le_suc F r r (le_refl F _)
  have hm:=bitlength_mono F HV s r (suc M r) hr hx Z W hZ hW hrx
  refine ⟨hr,hx,(pureGuard_model M _ _ 1 1).mpr ?_⟩
  change M.le r (suc M r) ∧ strict M M.zero (suc M r) ∧
    M.le (powM M hr 1) (powM M hx 1) ∧ Bracket M cnExp s r hr ∧ Bracket M cnExp s (suc M r) hx
  refine ⟨hrx,⟨F.B9 _,(F.B1 _).symm⟩,?_,Hr,Hx⟩
  change M.le (M.mul M.one hr) (M.mul M.one hx)
  rw [one_mul F HV s,one_mul F HV s]
  exact hm

structure InterpreterStreamTrace (M : Model) (g d x : M.Num) (I G E X F C W : M.Str) : Prop where
  data : EncodedStream M g d I G E X
  host : HostSem M x F X
  codeLen : M.length C=nv M BMarked.length
  code : FixedBits M C BMarked
  trace : Eval M (env (nv M BCode.q) (nv M (width BCode.q)) (M.mul (nv M 24) x)
      (ATGPaperIIINativeOnly.timeM M (streamBlocks M g d))) (strings C W F) (validNativeTraceFormula .search)

theorem B_stream_trace (M : Model) (HV : Satisfies M V0.Axiom) (p a : Nat)
    (hB : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (BGrant p a))
    (g d : M.Num) (I G E : M.Str) (n : NEnv M) (hn : n 0=streamBlocks M g d)
    (hguard : ∀ s : SEnv M,Eval M n s (pureGuard cnExp p a)) :
    ∃ X F C W,InterpreterStreamTrace M g d (n 1) I G E X F C W := by
  obtain ⟨X,hX⟩:=encodedStream_create M HV g d I G E
  let s : SEnv M:=fun _=>X
  obtain ⟨F,C,W,hF,hC,hW⟩:=hB n s (hguard s)
  let ss := push W (push C (push F s))
  have host :=(host_check_sem M n ss).mp hF
  have code := word_matrix_model M HV n ss BMarked 1 hC
  have trace :=(prefix_check_sem M BCode n ss).mp hW
  rw [hn] at trace
  exact ⟨X,F,C,W,hX,host,code.1,code.2,trace⟩

theorem B1_stream_trace (M : Model) (HV : Satisfies M V0.Axiom)
    (hB : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (BGrant 1 1))
    (g d : M.Num) (I G E : M.Str) :
    ∃ X F C W,InterpreterStreamTrace M g d (suc M (streamBlocks M g d)) I G E X F C W := by
  let r:=streamBlocks M g d
  let s : SEnv M:=tripleStr I G E
  obtain ⟨hr,hx,hg⟩:=full_scale_guard M HV s r
  let n:=guardEnv r (suc M r) hr hx
  apply B_stream_trace M HV 1 1 hB g d I G E n rfl
  intro ss
  exact (pureGuard_string_rebase M n s ss 1 1).mp hg

#print axioms full_scale_guard
#print axioms B_stream_trace
#print axioms B1_stream_trace
end ATGPaperIIIInterpreterSchedule
