import ModelD3014
import PaperIIActualPCMModel1070
import PaperIIPCMIOUSActual1068
import PaperIIBinarySourceInduction1071
import PaperIIBinarySourceSharp1071

namespace A3022
open A3006 A3014
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII.TypedNativeTotal ATG.PaperII.SourceMarkerClosure
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071 ATG.PaperII.BinaryCNCompiler1071
open ATG.PaperII.BinarySATFinal1071
open ATG.PaperII.PCMIndexedHull ATG.PaperII.BinarySourceTerms1071
open ATG.PaperII.BinarySharpSAT1071
open ATG.PaperII.ActualPCMModel1070 ATG.PaperII.PCMClosure ATG.PaperII.PCMFinite
open ATG.PaperII.PCMFiniteModel ATG.PaperII.PCMClockedChecker
open ATG.PaperII.RealizedOpen2418
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction ATG.BinaryPVProof
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
noncomputable section
local notation "Bits" => PaperI.Native.Bits
set_option maxHeartbeats 1500000

def actualClosed (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g):BClosed U g :=
  closure_from_compile U g cl (fun _ c=>code_compile actual_mul actual_notation c)

def FullOpen (M:Structure):Prop :=
  ∀ {n:Nat}(p:AOpen allCobham n), (∀ x,aliasStandard allCobham x p)→
    ∀ x:Env M n,aliasHolds allCobham M x p

def BareSharp (M:Structure):Prop :=
  (∀ {n:Nat}(p:Form n),Ax p→∀ x:Env M n,Holds M x p) ∧
  (∀ {n:Nat}(p:BForm (n+1)),Sharp p→∀ x:Env M n,Holds M x (ordinaryIND p))

theorem actual_source_full (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g):
    FullOpen (model U g (actualClosed U g cl)) ∧ BareSharp (model U g (actualClosed U g cl)):=by
  refine ⟨?_,?_,?_⟩
  · intro n p hp;exact alias_true_open U g _ p hp
  · exact noninduction_axioms U g _ (fun p x=>BinarySourceInduction1071.source_pind U g _ p x)
  · intro n p hp x;exact actual_sharp U g cl _ p hp x

theorem source_exact_D (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(hg:Covers g)
    (hQ:Cobham qNumerical):
    ∃ Q:Code 5,(∀ x,evalCode Q x=qNumerical x) ∧
      (Holds (model U g (actualClosed U g cl)) Fin.elim0 BinarySharpSAT1071.BinaryTDec ↔
        ModelD U g hg (actualClosed U g cl) Q):=by
  obtain ⟨Q,hQ,h⟩:=cobham_Q_model U g hg (actualClosed U g cl) hQ
  exact ⟨Q,hQ,(historical_binary_packed_iff U g cl hg _).trans h⟩

theorem pcm_positive_allFP (pcm:PCM V FP PS H PC)(hQ:Cobham qNumerical):
    ∃ (P:IndexedProblem)(cl:CNClosed P.U P.g)(hg:Covers P.g)(Q:Code 5),
      (∀ x,evalCode Q x=qNumerical x) ∧
      FullOpen (model P.U P.g (actualClosed P.U P.g cl)) ∧
      BareSharp (model P.U P.g (actualClosed P.U P.g cl)) ∧
      ModelD P.U P.g hg (actualClosed P.U P.g cl) Q :=by
  obtain ⟨P,cl,hg,ht,_⟩:=actual_pcm_model pcm
  obtain ⟨Q,hQ,h⟩:=cobham_Q_model P.U P.g hg (actualClosed P.U P.g cl) hQ
  have hP:PackedTotal P.U P.g:=(packed_signed_iff P.U P.g hg).mpr ((signed_typed_iff P.U P.g).mpr ht)
  have ho:=actual_source_full P.U P.g cl
  exact ⟨P,cl,hg,Q,hQ,ho.1,ho.2,h.mp hP⟩

theorem ious_positive_allFP (io:IOUS V FP H)(hQ:Cobham qNumerical):
    ∃ (P:IndexedProblem)(cl:CNClosed P.U P.g)(hg:Covers P.g)(Q:Code 5),
      (∀ x,evalCode Q x=qNumerical x) ∧
      FullOpen (model P.U P.g (actualClosed P.U P.g cl)) ∧
      BareSharp (model P.U P.g (actualClosed P.U P.g cl)) ∧
      ModelD P.U P.g hg (actualClosed P.U P.g cl) Q :=
  pcm_positive_allFP (PCMIOUSActual1068.actual_ious_implies_pcm io) hQ

#print axioms actual_source_full
#print axioms source_exact_D
#print axioms pcm_positive_allFP
#print axioms ious_positive_allFP
end
end A3022
