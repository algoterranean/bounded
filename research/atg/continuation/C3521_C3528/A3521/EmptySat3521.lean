import SatGrammar3495
import Success3428
namespace ATG.PAResearch.A3521
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3347 ATG.PAResearch.Z3339 ATG.PAResearch.Z3459 ATG.PAResearch.ROOT3495 ATG.PAResearch.D3428
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATGPaperIIIV0Arith
set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
include P in
theorem noNameSatZero3521(F N:A.α)(hF:@RawHead3331 M F N)(hs:NumericSat A P F)
 (hNo:¬∃name,Name3331 (GlobalRawCode M F N) name):N=A.zero:=by
 by_contra hn
 have hp:ltP A A.zero N:=(zero_or_pos A C N).resolve_left hn
 obtain ⟨w,hw⟩:=hs
 obtain ⟨_,_,cap,hc⟩:=(@verifier_split3331 M F w N).mp ((rawCheck_iff_global3339 A P F w N hF hp).mp hw)
 exact hNo ⟨cap,hc.2.2.1.2⟩

include P in
theorem emptyMarked3521(F:A.α)(hF:@RawHead3331 M F A.zero):
 (M).length F=oneA A∧(M).bit A.zero F:=by
 obtain ⟨hlen,hm⟩:=hF
 rw [actual_suc A P] at hlen
 change (M).length F=A.succ (A.mul (nv M 3) A.zero) at hlen
 rw [(C).mul0] at hlen
 exact ⟨hlen,actual_last_bit A P F A.zero hlen⟩

include P in
theorem emptyVal3521(F:A.α)(hF:@RawHead3331 M F A.zero):Check A P rawCheckD (rawEnv A F F):=by
 obtain ⟨hl,hm⟩:=emptyMarked3521 A P F hF
 apply (rawCheck_exact A P F F).mpr
 exact Or.inr ⟨hl,hm,hl,hm⟩

#print axioms noNameSatZero3521
#print axioms emptyMarked3521
#print axioms emptyVal3521
end ATG.PAResearch.A3521
