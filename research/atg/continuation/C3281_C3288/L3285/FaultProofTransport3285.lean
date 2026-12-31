import FailureSentence3285
import ProofTransport3285
namespace ATG.PAResearch.L3285
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L2709
open Arithmetic (feval)
set_option maxHeartbeats 3000000
attribute [local irreducible] closedFailure3285 closedRun3285 PA_TDec

theorem failureProofTransport3285(hc:HilbertComplete2805):
    Nonempty (HilbertPA (.imp (.neg PA_TDec) closedFailure3285))∧
    Nonempty (HilbertPA (.imp closedFailure3285 (.neg PA_TDec))):=by
  exact ⟨hc _ (fun A P ρ=>(closedFailureEquivalent3285 A P ρ).mpr),
    hc _ (fun A P ρ=>(closedFailureEquivalent3285 A P ρ).mp)⟩

theorem failureProvable3285(hc:HilbertComplete2805):
    Nonempty (HilbertPA (.neg PA_TDec))↔Nonempty (HilbertPA closedFailure3285):=by
  obtain ⟨⟨p⟩,⟨q⟩⟩:=failureProofTransport3285 hc
  exact ⟨fun ⟨r⟩=>⟨.mp p r⟩,fun ⟨r⟩=>⟨.mp q r⟩⟩

theorem failureNormalized3285(hc:HilbertComplete2805)
    (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ (normOf2797 (.neg PA_TDec))↔feval A ρ (normOf2797 closedFailure3285):=by
  obtain ⟨⟨p⟩,⟨q⟩⟩:=failureProofTransport3285 hc
  exact ⟨normHBL2_fixed A P ρ _ _ (normHBL1_fixed A P ρ p),
    normHBL2_fixed A P ρ _ _ (normHBL1_fixed A P ρ q)⟩

theorem exactFaultIndependence3285(hc:HilbertComplete2805):
    (¬Nonempty (HilbertPA PA_TDec)∧¬Nonempty (HilbertPA (.neg PA_TDec)))↔
    (¬Nonempty (HilbertPA closedRun3285)∧¬Nonempty (HilbertPA closedFailure3285)):=
  and_congr (not_congr (literalProvableTransport3285 hc).1) (not_congr (failureProvable3285 hc))

#print axioms failureProofTransport3285
#print axioms failureProvable3285
#print axioms failureNormalized3285
#print axioms exactFaultIndependence3285
end ATG.PAResearch.L3285
