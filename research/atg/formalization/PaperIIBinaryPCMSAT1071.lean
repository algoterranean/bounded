import PaperIIBinarySharpSAT1071
import PaperIIBinaryBridge1071
import PaperIIBinaryCNCompiler1071
import PaperIIBinarySourceTerms1071
/-! Literal binary SAT positive model from the exact old PCM model
and the actual canonical word projection. Only the still-separate
intrinsic binary operation compiler and source induction witnesses
are parameterized. No standard-equivalent sentence substitution. -/
namespace ATG.PaperII.BinaryPCMSAT1071
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.BinaryPVFOL ATG.BinaryPVBoundedInduction ATG.BinaryPVProof
open ATG.BinaryPVInheritedInduction ATG.BinaryPVOpenInduction
open ATG.PaperII.SourceModel ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII.BinaryStructure1071 ATG.PaperII.BinaryBridge1071
open ATG.PaperII.BinaryCNCompiler1071 ATG.PaperII.BinarySourceTerms1071
open ATG.PaperII.BinarySharpSAT1071 ATG.PaperII.ActualPCMModel1070
open ATG.PaperII.OrdinaryTV0Independence1070 ATG.PaperII.OrdinaryOldTotal1070
open ATG.PaperII.SourceOldBinding1069
open ATG.PaperII.PCMClosure ATG.PaperII.PCMFinite ATG.PaperII.PCMFiniteModel ATG.PaperII.PCMClockedChecker
open PNP.Complexity
noncomputable section
set_option maxHeartbeats 1200000
abbrev Bits:=PaperI.Native.Bits

def SourcePIND : Prop:=∀ (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(C:BClosed U g)
    {n:Nat}(p:OpenFormula (n+1))(x:Env (model U g C) n),
    ATG.BinaryPVFOL.Holds (model U g C) x (pind p)

def SourceSharpIND : Prop:=∀ (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(C:BClosed U g)
    {n:Nat}(p:BForm (n+1)),Sharp p→∀ x:Env (model U g C) n,
      ATG.BinaryPVFOL.Holds (model U g C) x (ordinaryIND p)

theorem binary_from_actual_PCM_source (pcm:PCM V FP PS H PC)(hne:PneqNP)
    (hm:MulCompiler)(hn:NotationCompiler)(hpind:SourcePIND)(hsharp:SourceSharpIND):
    ¬SharpProvable BinaryTDec ∧ ¬SharpProvable (.not BinaryTDec):=by
  obtain ⟨P,cl,hg,ht,hV0⟩:=actual_pcm_model pcm
  let C:BClosed P.U P.g:=closure_from_compile P.U P.g cl (fun _ c=>code_compile hm hn c)
  let B:=bridge P.U P.g cl C
  have hax : ∀ {n:Nat}(p:Form n),Ax p→∀ x:Env (model P.U P.g C) n,ATG.BinaryPVFOL.Holds (model P.U P.g C) x p:=
    noninduction_axioms P.U P.g C (hpind P.U P.g cl C)
  have hIND : ∀ {n:Nat}(p:BForm (n+1)),Sharp p→∀ x:Env (model P.U P.g C) n,ATG.BinaryPVFOL.Holds (model P.U P.g C) x (ordinaryIND p):=
    hsharp P.U P.g cl C
  apply binary_independence_from_actual_model hne (model P.U P.g C) (oldModel P.U P.g cl) B hax hIND
  intro n s
  exact typed_to_literal P.U P.g cl hg (actual_terminal_transfer P.U P.g cl hg) ht n s

#print axioms binary_from_actual_PCM_source
end
end ATG.PaperII.BinaryPCMSAT1071
