import PaperIIINativeStaticChecker
import PaperIIINativeEvalDynamic

namespace ATGPaperIIINativeStaticChecker
set_option linter.unusedSimpArgs false
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIGenericScanRank ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep
open ATGPaperIIINativePackedProject ATGPaperIIINativeDynamicChecker
open ATGPaperIIINativeCheckerLive ATGPaperIIICNBarePow
open ATGPaperIIINativeRailBound ATGPaperIIINativeInvariant ATGPaperIIINativePackedProject ATGPaperIIINativePackedLocal ATGPaperIIINativeDynamicChecker


theorem native_valid_at (M : Model) (HV : Satisfies M V0.Axiom)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (E F : M.Str) (hE : FixedBits M E E0) (hLen : M.length E=nv M E0.length)
    (n T : M.Num) (hFlen : M.length F=suc M n) (hFmark : M.bit n F) (hEval : NativeEvalAt M C n T) :
    ∃ W,Eval M (env (nv M C.q) (nv M (width C.q)) n T) (strings E W F) (validNativeTraceFormula .search) := by
  obtain ⟨W,hR,hL,hD⟩ := native_dynamic_at M HV C E0 hp E F hE n T hFlen hFmark hEval
  exact ⟨W,static_accept M HV C E0 hp E W F hE hLen hR hL n T,hD⟩

end ATGPaperIIINativeStaticChecker
#print axioms ATGPaperIIINativeStaticChecker.native_valid_at
