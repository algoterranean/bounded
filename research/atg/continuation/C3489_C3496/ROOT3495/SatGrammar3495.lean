import AllPad3347
import SourceReply3459
namespace ATG.PAResearch.ROOT3495
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3347 ATG.PAResearch.Z3339 ATG.PAResearch.Z3459
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATGPaperIIIV0Arith
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
-- Nonempty actual SAT (not an arbitrary mathematical encoding) implies
-- all original structural starting data of the genuine wrapper.
include P in
theorem nonemptySatGrammar3495(F:A.α)(hSat:NumericSat A P F)(hne:(M).length F≠oneA A):
 ∃N cap,ltP A A.zero N∧@RawHead3331 M F N∧
   GlobalRawGrammar M (GlobalRawCode M F N) N∧MaxName3331 (GlobalRawCode M F N) cap:=by
 obtain ⟨N,hl,hm,hg⟩:=sat_raw_valid3347 A P F hSat
 have hhead:@RawHead3331 M F N:=⟨hl,hm⟩
 have hNZ:N≠A.zero:=by
   intro he
   subst N
   apply hne
   rw [actual_suc A P] at hl
   change (M).length F=A.succ (A.mul (nv M 3) A.zero) at hl
   rw [(C).mul0] at hl
   exact hl
 have hN:ltP A A.zero N:=(zero_or_pos A C N).resolve_left (fun h=>hNZ h)
 obtain ⟨a,hval⟩:=hSat
 obtain ⟨_,_,cap,hw⟩:=(verifier_split3331 F a N).mp ((rawCheck_iff_global3339 A P F a N hhead hN).mp hval)
 exact ⟨N,cap,hN,hhead,hg,hw.2.2.1⟩

#print axioms nonemptySatGrammar3495
end ATG.PAResearch.ROOT3495
