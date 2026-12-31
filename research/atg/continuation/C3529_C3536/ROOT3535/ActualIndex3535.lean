import ExpandedSource3535
import FullExpansion3531
namespace ATG.PAResearch.ROOT3535
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2573
open ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3277 ATG.PAResearch.L3293 ATG.PAResearch.L3321 ATG.PAResearch.L3338
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.ROOT3519 ATG.PAResearch.Z3427 ATG.PAResearch.D3428 ATG.PAResearch.D3420 ATG.PAResearch.A3521 ATG.PAResearch.ROOT3527 ATG.PAResearch.Z3531
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open Arithmetic (feval)
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)

-- The same actual positive search receipt as before, but now the single
-- constant p is precisely the internally represented expanded O index.
abbrev ActualExpandedReceipt3535:=ExpandedOutput3535 A P (Expanded3531 A P)
include P in
theorem actualExpandedSource3535(ρ:A.Env)(hD:feval A ρ PA_TDec):
 WitnessSource3338 A P (ActualExpandedReceipt3535 A P):=
 expandedSource3535 A P (Expanded3531 A P) (actualExpanded3531 A P) ρ hD

include P in
theorem actualExpandedPositive3535(O c:A.α)(ρ:A.Env)(hD:feval A ρ PA_TDec)
 (release:WitnessRelease3338 A P O c (ActualExpandedReceipt3535 A P)):
 PositiveFast3321 A P O:=
 witnessToPositive3338 A P O c (ActualExpandedReceipt3535 A P) (actualExpandedSource3535 A P ρ hD) release

include P in
theorem actualExpandedEquiv3535(O c:A.α)(ρ:A.Env)
 (release:WitnessRelease3338 A P O c (ActualExpandedReceipt3535 A P))
 (sound:Sound3293 A P O)(cap:CapCompile3321 A P O):
 feval A ρ PA_TDec↔PositiveFast3321 A P O:=
 ⟨fun hd=>actualExpandedPositive3535 A P O c ρ hd release,positiveToOrdinary3321 A P O ρ sound cap⟩

#print axioms actualExpandedSource3535
#print axioms actualExpandedPositive3535
#print axioms actualExpandedEquiv3535
end ATG.PAResearch.ROOT3535
