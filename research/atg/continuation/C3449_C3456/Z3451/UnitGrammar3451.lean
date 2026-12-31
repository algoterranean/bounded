import FirstClauseCode3451
namespace ATG.PAResearch.Z3451
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3331 ATG.PAResearch.Z3443
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "HV" => literalPAV03205 A P
local notation "BF" => basic_facts M HV (fun _=>A.zero)

-- Any legal in-width appended unit keeps the actual original grammar
-- maximum. This is independent of truth or existence of any assignment.
include P in
theorem concatenatedUnitGrammar3451(F B V N variableIndex pol cap:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hcap:MaxName3331 (GlobalRawCode M F N) cap)
    (hp:pol=A.zero∨pol=oneA A)(hi:leP A variableIndex cap)
    (hCode:∀j c,SignedUnit3331 M variableIndex pol j c→RawCodeI M B j c)
    (hcat:MarkedConcat3443 A P (A.mul (nv M 3) N)
      (A.mul (nv M 3) (A.add variableIndex (nv M 5))) F B V):
    GlobalRawGrammar M (GlobalRawCode M V (A.add N (A.add variableIndex (nv M 5))))
      (A.add N (A.add variableIndex (nv M 5)))∧
    MaxName3331 (GlobalRawCode M V (A.add N (A.add variableIndex (nv M 5)))) cap:=by
  let U:=SignedUnit3331 M variableIndex pol
  let L:=A.add variableIndex (nv M 5)
  let S:=appendStream3331 (GlobalRawCode M F N) U N
  have hu:=signedUnitGrammar3331 BF HV (fun _=>A.zero) variableIndex pol hp
  have he:GlobalRawCode M V (A.add N L)=S:=by
    funext j c
    exact propext (concatenatedCodes3451 A P F B V N L U hg.1 hu.1
        (fun j c h=>⟨signed_code_bound3331 A P _ _ _ _ h,hCode j c h⟩) hcat j c)
  have hpos:strict M (M).zero L:=by
    obtain ⟨_,_,ho,_,_⟩:=hu.2
    simpa [ATGPaperIIIV0Arith.zero_add BF HV (fun _=>A.zero)] using (hu.1.1 _ _ ho).2
  have hS:=append_grammar3331 BF HV (fun _=>A.zero) _ _ _ _ hg hu hpos
  have hmax:=maxName_append3331 BF HV (fun _=>A.zero) (GlobalRawCode M F N) N variableIndex pol cap hg hp hcap hi
  change GlobalRawGrammar M (GlobalRawCode M V (A.add N L)) (A.add N L)∧MaxName3331 (GlobalRawCode M V (A.add N L)) cap
  rw [he]
  exact ⟨hS,hmax⟩

#print axioms concatenatedUnitGrammar3451
end ATG.PAResearch.Z3451
