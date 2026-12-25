import PaperIIIInterpreterEndpoint
import PaperIIIInterpreterResource

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open ATGPaperIIICNBarePow ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIICNBarePadding ATGPaperIIIGenericScanGrant
open ATGPaperIIIInterpreterGrant ATG.GuardedResourcePrograms

/-- Genuine polynomial-size dense monotone circuit evaluation at the
    identical rational scale as one original BGrant. The host is explicitly
    padded by a fixed power; neither a full TV0 premise nor a larger scale
    is used. Every produced MCVPView comes from actual B chronological W. -/
theorem B_same_scale_mcvp (M : Model) (HV : Satisfies M V0.Axiom)
    (p a K : Nat) (hp : 0<p) (hK : 0<K)
    (hB : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (BGrant p a))
    (g d r x hr hx : M.Num) (I G E : M.Str)
    (hguard : Eval M (guardEnv r x hr hx) (tripleStr I G E) (pureGuard cnExp p a))
    (hrpos : strict M M.zero r)
    (hg : M.le g (powM M (M.add (suc M r) (suc M r)) K))
    (hd : M.le d (powM M (M.add (suc M r) (suc M r)) K)) :
    ∃ Y,MCVPView M g d E G I Y := by
  let ss:=tripleStr I G E
  let BF:=basic_facts M HV ss
  let D:=streamDegree*K
  obtain ⟨C,hDC,hconst⟩:=padding_constant D p a hp
  have hb:=streamBlocks_power_bound M HV ss r g d K hK hg hd
  obtain ⟨hL,hX,hG⟩:=literal_host_padding BF HV ss r x hr hx (streamBlocks M g d) D C p a hguard hrpos hb hDC hconst
  let host:=powM M (M.add (suc M x) (suc M x)) C
  let n:=guardEnv (streamBlocks M g d) host hL hX
  have Hns : ∀ ss', Eval M n ss' (pureGuard cnExp p a) :=
    fun ss'=>(pureGuard_string_rebase M n ss ss' p a).mp hG
  obtain ⟨X,F,Cword,W,H⟩:=B_stream_trace M HV p a hB g d I G E n rfl Hns
  have hx' : M.le (streamBlocks M g d) host := (pureGuard_model M n ss p a).mp hG |>.1
  exact actual_mcvp_from_stream M HV g d host I G E X F Cword W H hx'

end ATGPaperIIIInterpreterSchedule
#print axioms ATGPaperIIIInterpreterSchedule.B_same_scale_mcvp
